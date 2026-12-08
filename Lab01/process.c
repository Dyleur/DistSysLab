/*
 * process.c - Minimal TCP client/server demo on port 9999.
 *
 * Usage:
 *   ./app 0 <anything>    run as server: bind, listen, accept one connection,
 *									recv one message, send one reply, exit.
 *   ./app 1 <anything>    run as client: connect, send one message,
 *									recv one reply, exit.
 *
 * The code has little to do with the actual assignment, it is just here as
 * an example of code that uses the hooks defined in hooks.c
 * In the assignment, all processes have the same role (there is no "server" nor
 * any "client") and the code must work with more than 2 processes.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <errno.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <pthread.h>
#include <sys/wait.h>

#define PORT          9999
#define BACKLOG       64
#define BUF_SIZE      256

#define MAX_PROCESSES 64
#define MAX_REQUESTS  1024
#define BASE_PORT     10000
#define MAX_OPERATIONS 256

typedef enum {
    MSG_REQUEST,
    MSG_ACK,
    MSG_RELEASE
} MessageType;

typedef struct {
    MessageType type;
    int sender;
    int timestamp;
    int request_timestamp;
} Message;

typedef struct {
    int timestamp;
    int pid;
} Request;

typedef struct {
    char instruction[10];
    int value;
    int wait_count;
} Operation;

static Operation operations[MAX_OPERATIONS];
static int operation_count = 0;
static int own_pid;
static int process_count;
static int lamport_clock;
static int running = 1;

static Request queue[MAX_REQUESTS];
static int queue_size;

static int ack_timestamp[MAX_PROCESSES];
static int release_count[MAX_PROCESSES];
static int completed_locks[MAX_PROCESSES];
static int expected_locks[MAX_PROCESSES];
static int waiting_request_timestamp = -1;

static pthread_mutex_t state_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t state_changed = PTHREAD_COND_INITIALIZER;
static int sockets[MAX_PROCESSES];
static pthread_mutex_t sockets_mutex = PTHREAD_MUTEX_INITIALIZER;

static void die(const char *msg);
static void usage(const char *prog);
static int recv_all(int fd, void *buffer, size_t size);
static int send_all(int fd, const void *buffer, size_t size);
static int all_peers_connected(void);
static void insert_request(int timestamp, int pid);
static void remove_request(int timestamp, int pid);
static int queue_head_is_own_request(int timestamp);
static int all_acknowledgements_received(int timestamp);
static void broadcast(Message *message);
static void process_message(Message *message);
static void *receiver_thread(void *argument);

void *server_thread(void *argument) {
    int server = socket(AF_INET, SOCK_STREAM, 0);

    if (server == -1)
        die("socket");

    int reuse = 1;
    setsockopt(server, SOL_SOCKET, SO_REUSEADDR,
               &reuse, sizeof(reuse));

    struct sockaddr_in address;
    memset(&address, 0, sizeof(address));

    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    address.sin_port = htons(BASE_PORT + own_pid);

    if (bind(server, (struct sockaddr *)&address,
             sizeof(address)) == -1)
        die("bind");

    if (listen(server, BACKLOG) == -1)
        die("listen");

    // Chaque processus accepte uniquement les processus
    // ayant un PID inférieur.
    for (int i = 0; i < own_pid; i++) {
        int client = accept(server, NULL, NULL);

        if (client == -1)
            die("accept");

        int peer_pid;

        if (recv_all(client, &peer_pid, sizeof(peer_pid)) == -1)
            die("recv peer PID");

        peer_pid = ntohl(peer_pid);

        pthread_mutex_lock(&sockets_mutex);
        sockets[peer_pid] = client;
        pthread_mutex_unlock(&sockets_mutex);

        printf("P%d received connection from P%d\n",
               own_pid, peer_pid);
    }

    close(server);
    return NULL;
}

static void connect_to_peers(void) {
    for (int peer = own_pid + 1;
         peer < process_count;
         peer++) {

        int fd = -1;
        struct sockaddr_in address;

        while (fd == -1) {
            fd = socket(AF_INET, SOCK_STREAM, 0);

            memset(&address, 0, sizeof(address));
            address.sin_family = AF_INET;
            address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            address.sin_port = htons(BASE_PORT + peer);

            if (connect(fd, (struct sockaddr *)&address,
                        sizeof(address)) == -1) {
                close(fd);
                fd = -1;
                usleep(10000);
            }
        }

        int pid_to_send = htonl(own_pid);

        if (send(fd, &pid_to_send,
                 sizeof(pid_to_send), 0) == -1)
            die("send peer PID");

        pthread_mutex_lock(&sockets_mutex);
        sockets[peer] = fd;
        pthread_mutex_unlock(&sockets_mutex);

        printf("P%d connected to P%d\n",
               own_pid, peer);
    }
}

static void die(const char *msg) {
    perror(msg);
    exit(EXIT_FAILURE);
}

static void usage(const char *prog) {
    fprintf(stderr, "Usage: %s <id> <file>\n", prog);
}

static int recv_all(int fd, void *buffer, size_t size) {
    char *position = buffer;
    size_t remaining = size;

    while (remaining > 0) {
        ssize_t received = recv(fd, position, remaining, 0);

        if (received <= 0)
            return -1;

        position += received;
        remaining -= received;
    }

    return 0;
}

static int send_all(int fd, const void *buffer, size_t size) {
    const char *position = (const char *)buffer;
    size_t remaining = size;

    while (remaining > 0) {
        ssize_t sent = send(fd, position, remaining, 0);
        if (sent <= 0)
            return -1;
        position += sent;
        remaining -= sent;
    }

    return 0;
}

static int all_peers_connected(void) {
    int result = 1;

    pthread_mutex_lock(&sockets_mutex);

    for (int i = 0; i < process_count; i++) {
        if (i != own_pid && sockets[i] == -1) {
            result = 0;
            break;
        }
    }

    pthread_mutex_unlock(&sockets_mutex);

    return result;
}

static void insert_request(int timestamp, int pid) {
    if (queue_size >= MAX_REQUESTS)
        die("request queue is full");

    int position = queue_size;
    while (position > 0) {
        Request previous = queue[position - 1];
        if (previous.timestamp < timestamp ||
            (previous.timestamp == timestamp && previous.pid < pid))
            break;

        queue[position] = previous;
        position--;
    }

    queue[position].timestamp = timestamp;
    queue[position].pid = pid;
    queue_size++;
}

static void remove_request(int timestamp, int pid) {
    for (int i = 0; i < queue_size; i++) {
        if (queue[i].timestamp == timestamp && queue[i].pid == pid) {
            memmove(&queue[i], &queue[i + 1],
                    (size_t)(queue_size - i - 1) * sizeof(Request));
            queue_size--;
            return;
        }
    }
}

static int queue_head_is_own_request(int timestamp) {
    return queue_size > 0 &&
           queue[0].timestamp == timestamp &&
           queue[0].pid == own_pid;
}

static int all_acknowledgements_received(int timestamp) {
    for (int i = 0; i < process_count; i++) {
        if (i != own_pid && ack_timestamp[i] < timestamp)
            return 0;
    }
    return 1;
}

static void broadcast(Message *message) {
    pthread_mutex_lock(&sockets_mutex);

    for (int i = 0; i < process_count; i++) {
        if (i == own_pid)
            continue;

        if (sockets[i] != -1 && send_all(sockets[i], message, sizeof(*message)) == -1)
            fprintf(stderr, "P%d: failed to send message to P%d\n", own_pid, i);
    }

    pthread_mutex_unlock(&sockets_mutex);
}

static void process_message(Message *message) {
    pthread_mutex_lock(&state_mutex);

    fprintf(stderr,
            "P%d receive type=%d from=P%d lc_msg=%d req=%d lc_local=%d\n",
            own_pid, message->type, message->sender,
            message->timestamp, message->request_timestamp,
            lamport_clock);

    if (lamport_clock < message->timestamp)
        lamport_clock = message->timestamp;
    lamport_clock++;

    if (message->type == MSG_REQUEST) {
        insert_request(message->request_timestamp, message->sender);

        lamport_clock++;
        Message ack;
        ack.type = MSG_ACK;
        ack.sender = own_pid;
        ack.timestamp = lamport_clock;
        ack.request_timestamp = message->request_timestamp;

        fprintf(stderr,
                "P%d send ACK to=P%d for_req=%d ack_lc=%d\n",
                own_pid, message->sender,
                message->request_timestamp, ack.timestamp);

        pthread_mutex_unlock(&state_mutex);

        pthread_mutex_lock(&sockets_mutex);
        int fd = sockets[message->sender];
        if (fd != -1)
            send_all(fd, &ack, sizeof(ack));
        pthread_mutex_unlock(&sockets_mutex);

        pthread_mutex_lock(&state_mutex);
        pthread_cond_broadcast(&state_changed);
        pthread_mutex_unlock(&state_mutex);
        return;
    }

    if (message->type == MSG_ACK) {
        fprintf(stderr,
                "P%d receive ACK from=P%d for_req=%d waiting=%d ack_lc=%d\n",
                own_pid, message->sender,
                message->request_timestamp,
                waiting_request_timestamp, message->timestamp);

        if (message->request_timestamp == waiting_request_timestamp &&
            message->timestamp >= waiting_request_timestamp) {
            ack_timestamp[message->sender] = waiting_request_timestamp;
        }

        pthread_cond_broadcast(&state_changed);
        pthread_mutex_unlock(&state_mutex);
        return;
    }

    if (message->type == MSG_RELEASE) {
        remove_request(message->request_timestamp, message->sender);
        completed_locks[message->sender]++;
        release_count[message->sender]++;

        fprintf(stderr,
                "P%d receive RELEASE from=P%d req=%d completed=%d\n",
                own_pid, message->sender,
                message->request_timestamp,
                completed_locks[message->sender]);

        pthread_cond_broadcast(&state_changed);
    }

    pthread_mutex_unlock(&state_mutex);
}

static void *receiver_thread(void *argument) {
    int peer = *(int *)argument;
    free(argument);

    int fd = sockets[peer];
    while (fd != -1) {
        Message message;
        if (recv_all(fd, &message, sizeof(message)) == -1)
            break;

        process_message(&message);
    }

    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        usage(argv[0]);
        return EXIT_FAILURE;
    }

    own_pid = atoi(argv[1]);
    const char *test_file = argv[2];

    FILE *file = fopen(test_file, "r");
    if (file == NULL) {
        perror("Failed to open test file");
        return EXIT_FAILURE;
    }

    char line[256];
    if (fgets(line, sizeof(line), file) == NULL) {
        fprintf(stderr, "Empty test file\n");
        fclose(file);
        return EXIT_FAILURE;
    }

    process_count = atoi(line);
    if (own_pid < 0 || own_pid >= process_count) {
        fprintf(stderr, "Invalid process ID: %d\n", own_pid);
        fclose(file);
        return EXIT_FAILURE;
    }

    for (int i = 0; i < MAX_PROCESSES; i++) {
        sockets[i] = -1;
        ack_timestamp[i] = -1;
        completed_locks[i] = 0;
        expected_locks[i] = 0;
    }

    operation_count = 0;
    int wait_required[MAX_PROCESSES];
    for (int i = 0; i < MAX_PROCESSES; i++)
        wait_required[i] = 0;

    while (fgets(line, sizeof(line), file)) {
        int pid;
        char instruction[20];

        if (sscanf(line, "%d %19s", &pid, instruction) != 2)
            continue;

        if (pid >= 0 && pid < process_count &&
            strcmp(instruction, "Lock") == 0)
            expected_locks[pid]++;

        if (pid != own_pid)
            continue;

        if (strcmp(instruction, "Lock") == 0) {
            int duration;
            if (sscanf(line, "%d Lock %d", &pid, &duration) == 2) {
                strcpy(operations[operation_count].instruction, "Lock");
                operations[operation_count].value = duration;
                operations[operation_count].wait_count = 0;
                operation_count++;
            }
        } else if (strcmp(instruction, "Wait") == 0) {
            int target;
            if (sscanf(line, "%d Wait %d", &pid, &target) == 2 &&
                target >= 0 && target < process_count) {
                wait_required[target]++;
                strcpy(operations[operation_count].instruction, "Wait");
                operations[operation_count].value = target;
                operations[operation_count].wait_count = wait_required[target];
                operation_count++;
            }
        }
    }

    fclose(file);

    pthread_t server;
    if (pthread_create(&server, NULL, server_thread, NULL) != 0)
        die("pthread_create");

    connect_to_peers();

    while (!all_peers_connected())
        usleep(10000);

    pthread_t receiver_threads[MAX_PROCESSES];
    int receiver_count = 0;

    for (int peer = 0; peer < process_count; peer++) {
        if (peer == own_pid)
            continue;

        int *peer_copy = malloc(sizeof(*peer_copy));
        if (peer_copy == NULL)
            die("malloc");
        *peer_copy = peer;

        if (pthread_create(&receiver_threads[receiver_count], NULL,
                           receiver_thread, peer_copy) != 0)
            die("pthread_create receiver");
        receiver_count++;
    }

    for (int i = 0; i < operation_count; i++) {
        if (strcmp(operations[i].instruction, "Wait") == 0) {
            int target = operations[i].value;
            int required = operations[i].wait_count;

            pthread_mutex_lock(&state_mutex);
            while (completed_locks[target] < required)
                pthread_cond_wait(&state_changed, &state_mutex);
            pthread_mutex_unlock(&state_mutex);
            continue;
        }

        if (strcmp(operations[i].instruction, "Lock") == 0) {
            int duration = operations[i].value;

            pthread_mutex_lock(&state_mutex);
            lamport_clock++;
            waiting_request_timestamp = lamport_clock;
            ack_timestamp[own_pid] = waiting_request_timestamp;

            for (int j = 0; j < process_count; j++) {
                if (j != own_pid)
                    ack_timestamp[j] = -1;
            }

            insert_request(waiting_request_timestamp, own_pid);

            Message request;
            request.type = MSG_REQUEST;
            request.sender = own_pid;
            request.timestamp = waiting_request_timestamp;
            request.request_timestamp = waiting_request_timestamp;
            pthread_mutex_unlock(&state_mutex);

            broadcast(&request);

            pthread_mutex_lock(&state_mutex);
            while (!queue_head_is_own_request(waiting_request_timestamp) ||
                   !all_acknowledgements_received(waiting_request_timestamp)) {
                fprintf(stderr,
                        "P%d waiting req=%d head=%d all_acks=%d lamport=%d\n",
                        own_pid, waiting_request_timestamp,
                        queue_head_is_own_request(waiting_request_timestamp),
                        all_acknowledgements_received(waiting_request_timestamp),
                        lamport_clock);
                pthread_cond_wait(&state_changed, &state_mutex);
            }
            fprintf(stderr,
                    "P%d can enter critical req=%d lamport=%d\n",
                    own_pid, waiting_request_timestamp, lamport_clock);
            pthread_mutex_unlock(&state_mutex);

            char command[128];
            snprintf(command, sizeof(command), "./critical %d %d", own_pid, duration);
            if (system(command) == -1)
                die("system critical");

            pthread_mutex_lock(&state_mutex);
            remove_request(waiting_request_timestamp, own_pid);
            lamport_clock++;

            Message release;
            release.type = MSG_RELEASE;
            release.sender = own_pid;
            release.timestamp = lamport_clock;
            release.request_timestamp = waiting_request_timestamp;

            completed_locks[own_pid]++;
            waiting_request_timestamp = -1;
            pthread_cond_broadcast(&state_changed);
            pthread_mutex_unlock(&state_mutex);

            broadcast(&release);
        }
    }

    pthread_mutex_lock(&state_mutex);
    while (1) {
        int all_finished = 1;
        for (int i = 0; i < process_count; i++) {
            if (completed_locks[i] < expected_locks[i]) {
                all_finished = 0;
                break;
            }
        }
        if (all_finished)
            break;

        pthread_cond_wait(&state_changed, &state_mutex);
    }
    pthread_mutex_unlock(&state_mutex);

    for (int i = 0; i < MAX_PROCESSES; i++) {
        if (sockets[i] != -1) {
            shutdown(sockets[i], SHUT_RDWR);
            close(sockets[i]);
            sockets[i] = -1;
        }
    }

    for (int i = 0; i < receiver_count; i++)
        pthread_join(receiver_threads[i], NULL);

    return EXIT_SUCCESS;
}
