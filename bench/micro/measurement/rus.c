/* rus <cmd...> : run a command and print its peak resident memory in MB on stderr (its child is forked from this small process) */
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int c, char **v) {
    pid_t p = fork(); int st; struct rusage r;
    if (!p) { execvp(v[1], v + 1); _exit(127); }
    wait4(p, &st, 0, &r); fprintf(stderr, "%.1f MB\n", r.ru_maxrss / 1024.0); return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
