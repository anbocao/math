"""Run the two bounds. Extra computations are enabled by --full."""
import os
import sys
import subprocess
import tempfile
from pathlib import Path
import constants
import deletions

root=Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault('OMP_NUM_THREADS','6')
cxx=os.environ.get('CXX','g++')
full='--full' in sys.argv
def run(name, dataset=False):
    out=Path(tmp)/(name+'.exe')
    flags=['-std=c++17','-O3','-Wall','-Wextra']
    if os.environ.get('OPENMP','1')=='1':
        flags.append('-fopenmp')
    else:
        flags.append('-Wno-unknown-pragmas')
    flags.extend(os.environ.get('EXTRA_FLAGS','').split())
    print('Running',name,flush=True)
    subprocess.run([cxx,*flags,name+'.cpp','-o',str(out)],check=True)
    data=(root/'points39.txt').read_bytes() if dataset else b''
    output=subprocess.run([str(out)],input=data,check=True,stdout=subprocess.PIPE).stdout.decode()
    for line in output.splitlines():
        if line.startswith(('interval ', 'block ')) or line[:1].isdigit():
            continue
        print(line,flush=True)
    if name in ('lower','tangent'):
        rows=[list(map(int,l.split()[1:])) for l in output.splitlines() if l.startswith('interval ')]
        for lo,hi,threshold in [(1000,20000,240000),(1940000,2060000,340000)]:
            next_left=lo
            for a,b,n,L,d,u in sorted(rows):
                if lo<=a<hi:
                    if a!=next_left or b<=a or u>threshold:
                        raise ValueError('Invalid radial subdivision')
                    next_left=b
            if next_left!=hi:
                raise ValueError('Incomplete radial subdivision')
        if name=='tangent':
            blocks=[l.split() for l in output.splitlines() if l.startswith('block ')]
            if [int(t[1]) for t in blocks]!=list(range(1,49)) or any(int(t[3])>240000 or int(t[-1])!=0 for t in blocks):
                raise ValueError('Tangent check failed')
        elif 'All radial intervals certified.' not in output:
            raise ValueError('Missing completion message')
    if dataset and 'PROVED: no cover.' not in output:
        raise ValueError('No proof')
    if name=='direct' and 'No cover.' not in output:
        raise ValueError('No direct proof')

if __name__=='__main__':
    subprocess.run([sys.executable,'arc442.py'],check=True)
    constants.check()
    deletions.check(39)
    with tempfile.TemporaryDirectory() as tmp:
        run('lower')
        run('box_check',True)
        if full:
            run('tangent')
            run('circle_check',True)
            run('direct')
    print('All requested checks passed.')
