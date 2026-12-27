# gsweep.py : writes sweep_<M>.cpp ; each prints  M K N  loop dot fixed_nn fixed_nt   (ns per call)
Ms=[2,3,4,5,6,8,10,13,18,24]; Ks=[2,3,4,6,8,13,24]; Ns=[1,2,3,4,5,6,8,11,16,24,33]
for M in Ms:
    b='\n'.join(f'  one<{M},{K},{N}>();' for K in Ks for N in Ns)
    open(f'sweep_{M}.cpp','w').write('#include "sweep.hpp"\nint main() {\n'+b+'\n}\n')
