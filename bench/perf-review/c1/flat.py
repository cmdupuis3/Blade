# hand prototype: dense rank-2 arrays without a row table (base + i*stride). flat.py name [array names kept as table]
import re,sys
n=sys.argv[1]; keep=set(sys.argv[2:])
s=open(f'k/{n}.cpp').read()
P='''
template<class T> struct FlatRows { T* base; size_t stride; T* operator[](size_t i) const { return base + i * stride; } };
struct Flat2 { FlatRows<double> data; const size_t* extents; double* operator[](size_t i) const { return data[i]; } };
static inline FlatRows<double> flat_alloc(const size_t* e) { return { blade_pool::alloc<double>(e[0]*e[1]), e[1] }; }
static inline void flat_free(FlatRows<double> d, const size_t* e) { blade_pool::release(d.base, e[0]*e[1]); }
namespace nested_array_utilities { static inline double* pool_base(FlatRows<double> d) { return d.base; } }
'''
out=[]
for l in s.split('\n'):
    if not any(re.search(rf'\b{k}\b',l) for k in keep):
        l=l.replace('Array<double, 2>','Flat2').replace('allocate<typename promote<double, 2>::type, nullptr>(','flat_alloc(').replace('deflat_alloc(','flat_free(')
    out.append(l)
s='\n'.join(out)
i=s.index('// Run record (BLADE_RUN_RECORD)')
open(f'k/c1_flat_{n}.cpp','w').write(s[:i]+P+s[i:])
