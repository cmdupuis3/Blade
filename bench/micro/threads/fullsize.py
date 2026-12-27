# fullsize.py <bench/kernels> <kernel...>: each kernel's source at its full size, as <kernel>.blade in this folder.
import json, re, sys
for k in sys.argv[2:]:
    sizes = json.load(open(f'{sys.argv[1]}/{k}/kernel.json'))['sizes']['full']
    out = []
    for line in open(f'{sys.argv[1]}/{k}/{k}.blade'):
        m = re.search(r'//\s*SIZE\s+(\w+)\s*$', line)
        if m:
            i = line.index('//')
            line = re.sub(r'\b\d+\b(?!.*\b\d+\b)', str(sizes[m[1]]), line[:i]) + line[i:]
        out.append(line)
    open(f'{k}.blade', 'w').writelines(out)
