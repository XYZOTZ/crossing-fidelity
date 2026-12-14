from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import json


def power_sequence(a,b,n):
    # 返回归一化前的奇异值平方和每个数出现的次数。
    return [(a**i*b**(n-i),comb(n,i)) for i in range(n+1)]


def prefix_weights(groups):
    total = sum(mass*size for mass,size in groups)
    assert total > 0
    return [Fraction(mass,total) for mass,size in sorted(groups, reverse=True) for _ in range(size)]


def best_by_sorting(a,b,ranks):
    # 只允许一种切分时，最优相似度等于最大的 r 个归一化奇异值平方之和。
    energies = sorted((x*y for x,y in product(a,b)),reverse=True)
    assert sum(energies) == 1
    prefix = [Fraction(0)]
    for t in energies:
        prefix.append(prefix[-1]+t)
    return [prefix[min(r,len(energies))] for r in ranks]


def dyadic_bound(a,b,r):
    return max(x*y*min(i*j,r) for i,x in enumerate(a,1) for j,y in enumerate(b,1))


def type_bounds(u,v,r):
    denominator = sum(x*size for x,size in u)*sum(y*size for y,size in v)
    blocks = [Fraction(x*y*min(i*j,r),denominator) for (x,i),(y,j) in product(u,v)]
    return max(blocks),sum(blocks)


def run():
    tests = 0
    for u,v in [
        ([(7,1),(2,3),(0,4)],[(8,2),(6,3),(3,5)]),
        ([(8,1),(0,4)],[(1,5)]),
        ([(3,3),(2,4)],[(35,2),(5,4),(1,3)]),
        ([(1,1)],[(1,1)]),
    ]:
        a,b=prefix_weights(u),prefix_weights(v)
        j = len(a).bit_length()*len(b).bit_length()
        orders = list(range(1,len(a)*len(b)+2))
        for r,f in zip(orders,best_by_sorting(a,b,orders),strict=True):
            lower=dyadic_bound(a,b,r)
            assert lower <= f <= j*lower
            tests += 1
    bins = 0
    for x,y,n in product(((9,1),(1,1),(3,2)),((7,3),(1,1),(1,0)),range(1,8)):
        u = power_sequence(*x,n)
        v = power_sequence(*y,n)
        a,b=prefix_weights(u),prefix_weights(v)
        orders = [1,2**n,2**(2*n-1),3**n,4**n]
        for r,f in zip(orders,best_by_sorting(a,b,orders),strict=True):
            lo,hi=type_bounds(u,v,r)
            assert lo<=f<=hi
            bins+=1
    return dict(finite_prefix_cases=tests,exact_frequency_cases=bins,largest_dimension_per_side=128,
                restriction="仅使用一种切分，逐个比较精确奇异值平方和与分组界")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请保留 Python 断言。")
    info = run()
    print(info)
    Path(__file__).with_name("weight-results.json").write_text(
        json.dumps(info,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
