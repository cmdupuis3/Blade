#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int c,char**v){(void)c;pid_t p=fork();if(!p){execvp(v[1],v+1);_exit(127);}int s;struct rusage r;wait4(p,&s,0,&r);
fprintf(stderr,"[rus] minflt=%ld maxrss=%ld kB utime=%.4f stime=%.4f\n",r.ru_minflt,r.ru_maxrss,r.ru_utime.tv_sec+r.ru_utime.tv_usec*1e-6,r.ru_stime.tv_sec+r.ru_stime.tv_usec*1e-6);return WEXITSTATUS(s);}
