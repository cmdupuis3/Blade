#!/usr/bin/env python3
"""store_audit.py <exe> ... : are the named arrays written? Counts the program's page faults against the pages of its named arrays.
Anonymous memory is faulted in 16 KB steps on this kernel (hugepages-16kB = always). A page that is only read, or never touched, does not
produce the expected count: an untouched array gives none, a read-only one gives one fault per 4 KB. `floor` is a program that does nothing."""
import os, resource, subprocess, sys
CELLS = {'saxpy': 3*2000003, 'dot': 2*3000017, 'twofir': 3*2000003 - 22, 'fusedchain': 2000003, 'onepass': 5000011}
def faults(a):
    b = resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt
    subprocess.run([a], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env={**os.environ, 'OMP_NUM_THREADS': '1'}, check=True)
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt - b
bad = 0
for a in sys.argv[1:]:
    # (the least of three: the kernel falls back to 4 KB pages when it has no 16 KB ones at hand, which only adds faults)
    k = os.path.basename(a).split('.')[0]; f = min(faults(a) for _ in range(3)); need = CELLS[k]*8/16384
    ok = need <= f <= need + 400; bad += not ok       # 400: loader, libstdc++, stacks; less than half of the smallest array here (977)
    print(f"{os.path.basename(a):22s} faults {f:6d}  expected {need:6.0f} + start-up  {'stored' if ok else 'NOT AS EXPECTED'}")
sys.exit(bad != 0)
