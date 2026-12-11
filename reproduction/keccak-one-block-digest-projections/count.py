"""Count the actual subcircuit reached by Ethereum output bits."""
from functools import cache
rho=(0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14)
@cache
def operands(bit):
    o,z=divmod(bit,64)
    x,y=o%5,o//5
    out=set()
    for shift in (0,1,2):
        dest=(x+shift)%5+5*y
        a=(dest%5+3*(dest//5))%5
        b=dest%5
        lane=a+5*b
        z0=(z-rho[lane])%64
        out.add(lane*64+z0)
        for row in range(5):
            out.add(64*((a+4)%5+5*row)+z0)
            out.add(64*((a+1)%5+5*row)+(z0-1)%64)
    return frozenset(out)
def count(out):
    levels=[set(out)]
    while len(levels)<24:
        current=levels[-1]
        levels.append(set().union(*(operands(i) for i in current)))
    return [len(level) for level in levels]
if __name__=='__main__':
    for desc,output in [('one bit',[0]),('one byte',range(8)),('selector',range(32)),('EOA address',range(96,256)),('32-byte digest',range(256))]:
        c=count(output)
        print(desc,c[:6],sum(c))
