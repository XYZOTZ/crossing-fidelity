from itertools import product
from math import sqrt, isclose
from pathlib import Path
from random import Random
import json


# 实部、虚部分开存为 Python 整数，避免四阶矩求和时的浮点误差。
alphabet = ((0,0), (1,1), (1,-1), (-1,1), (-1,-1))


def random_hermitian(size, seed):
    rng = Random(seed)
    y = [[(0,0) for _ in range(size)] for _ in range(size)]
    for i in range(size):
        y[i][i] = (i+2,0)
        for j in range(i):
            a,b = rng.randint(-4,4),rng.randint(-5,5)
            y[i][j],y[j][i] = (a,b),(a,-b)
    return y


def norm2(mat):
    return sum(a*a+b*b for row in mat for a,b in row)


def partial(y,m,n,first):
    p,q = (n,m) if first else (m,n)
    def pos(i,j):
        return j*n+i if first else i*n+j
    return [[tuple(sum(y[pos(i,t)][pos(j,t)][part] for t in range(q)) for part in range(2))
            for j in range(p)] for i in range(p)]


def compress(y,m,n,h,k,word):
    t = []
    for u,v in product(range(h),range(k)):
        row = []
        for i,j in product(range(m),range(n)):
            a,b = word[u*m+i]
            c,d = word[h*m+v*n+j]
            row.append((a*c-b*d,a*d+b*c))
        t.append(row)
    # 逐项计算 T Y T*，没有使用期望公式。
    left = []
    for row in t:
        vec = []
        for column in zip(*y,strict=True):
            re,im = 0,0
            for (a,b),(c,d) in zip(row,column,strict=True):
                re += a*c-b*d
                im += a*d+b*c
            vec.append((re,im))
        left.append(vec)
    sq,trace = 0,0
    for u,vec in enumerate(left):
        for v,row in enumerate(t):
            re,im = 0,0
            for (a,b),(c,d) in zip(vec,row,strict=True):
                re += a*c+b*d
                im += b*c-a*d
            sq += re*re+im*im
            if u == v:
                assert im == 0
                trace += re
    return trace,sq


def moments(m,n,h,k):
    y = random_hermitian(m*n,20261214+m*1000+n*100+h*10+k)
    tr = sum(y[i][i][0] for i in range(m*n))
    p1,p2 = partial(y,m,n,True),partial(y,m,n,False)
    assert norm2(p1) != norm2(p2)
    totals = [0,0,0,0]
    samples = 0
    for word in product(alphabet,repeat=h*m+k*n):
        weight = 4**word.count((0,0))
        trace,sq = compress(y,m,n,h,k,word)
        totals[0] += weight
        totals[1] += weight*trace
        totals[2] += weight*sq
        totals[3] += weight*trace**2
        samples += 1
    size = h*k
    mass = 8**(h*m+k*n)
    expected = size**2*norm2(y)+h*k*k*norm2(p1)+h*h*k*norm2(p2)+size*tr**2
    assert totals[0] == mass and totals[1] == mass*size*tr and totals[2] == mass*expected
    assert totals[0]*totals[3] >= totals[1]**2
    return dict(input=[m,n],output=[h,k],assignments=samples,mass=mass,
                expected_trace=size*tr,expected_squared_norm=expected,partial_norms=[norm2(p1),norm2(p2)])


def variation():
    # 选取自伴但非半正定的实例。W 是若干局部交换算子的非负整数和。
    # 每个 P 对应 (P⊗P) Swap。其与 U⊗V 的配对为 Tr(PUPV)，模长最多 rank P。
    # 若另加非负的对角项，在 U=V=I 处仍取到最大值。
    rng = Random(7842)
    count = 0
    def matrix(d):
        a = random_hermitian(d,rng.randrange(2**32))
        for i in range(d):
            a[i][i]=(rng.randint(-8,8),0)
        return a
    for d in (2,3,4,5,8):
        for _ in range(180):
            blocks = [(rng.randint(1,6),[i for i in range(d) if rng.getrandbits(1)]) for _ in range(4)]
            blocks.append((3,list(range(d))))
            weights = [[rng.randrange(3) for _ in range(d)] for _ in range(d)]
            diag = [sum(w for w,p in blocks if i in p) for i in range(d)]
            rho = [x+sum(row) for x,row in zip(diag,weights,strict=True)]
            sig = [x+sum(col) for x,col in zip(diag,zip(*weights,strict=True),strict=True)]
            a,b = matrix(d),matrix(d)
            cross = sum(weights[i][j]*a[i][i][0]*b[j][j][0] for i,j in product(range(d),repeat=2))
            cross += sum(w*(a[i][j][0]*b[j][i][0]-a[i][j][1]*b[j][i][1])
                         for w,p in blocks for i,j in product(p,repeat=2))
            bound1 = sum(z*norm2([row]) for z,row in zip(rho,a,strict=True))
            bound2 = sum(z*norm2([row]) for z,row in zip(sig,b,strict=True))
            assert cross**2 <= bound1*bound2
            assert sum(rho) == sum(sig)
            count += 1
    return count


def regions():
    # 用独立的二分法优化受边长约束的圆内矩形，核对闭式含边界的全部分支。
    count = 0
    for a,b in product(range(1,8),repeat=2):
        for x,y in product(range(0,2*(a+b)+1),repeat=2):
            r,s = x/2,y/2
            limit = (r*r+s*s)/2
            t = sqrt(2*limit)
            m = min(a,b)
            closed = t if t <= 2*m else min(a+b,max(r,s,m+sqrt(limit-m*m)))
            low,high = 0.0,float(a+b)
            for _ in range(50):
                area = (low+high)/2
                lo,hi = max(0,area-b),min(a,area)
                u = max(lo,min(hi,area/2))
                if area <= max(r,s) or u*u+(area-u)**2 <= limit:
                    low = area
                else:
                    high = area
            assert isclose(low,closed,rel_tol=0,abs_tol=3e-14)
            assert (closed == a+b) == (max(r,s) >= a+b or r*r+s*s >= 2*(a*a+b*b))
            count += 1
    return count


def dyadic():
    sizes = 0
    for width in range(1,10001):
        ns=[min(1<<j,width+1-(1<<j)) for j in range(width.bit_length())]
        assert sum(ns)==width and all(n <= 2**j for j,n in enumerate(ns))
        sizes += 1
    return sizes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请保留 Python 断言。")
    cases = [(2,2,1,1),(2,2,2,1),(2,2,1,2),(3,2,1,2),(2,3,2,1)]
    report = dict(moments=[moments(*case) for case in cases],hessian_examples=variation(),
                  exponent_tests=regions(),spectrum_sizes=dyadic())
    report["total_assignments"] = sum(x["assignments"] for x in report["moments"])
    print(json.dumps(report,ensure_ascii=False))
    Path(__file__).with_name("compression-results.json").write_text(
        json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
