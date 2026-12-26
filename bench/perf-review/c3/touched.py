# pages touched per arm: an array whose stores were eliminated is not faulted in
import os,sys,subprocess
for x in sys.argv[1:]:
    p=subprocess.Popen(['bash','-c','exec "$0" >/dev/null',x],env={**os.environ,'OMP_NUM_THREADS':'1'}); _,st,ru=os.wait4(p.pid,0)
    print(f"{x:28s} maxrss {ru.ru_maxrss/1024:7.1f} MB  minflt {ru.ru_minflt}")
