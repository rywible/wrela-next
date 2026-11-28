#!/usr/bin/env python3
"""Numbers for theory/Theory/Air. Lengths in pixels; a cell is 2.5 px, a hole's reach 0.354 px.

1. `loose_reach`: the widest copy one far point holds, by the field's bound L, and how many
   points a triangle of a cell wants (its copy cut in four until each piece is held).
2. `tangent_step`, `miss_ahead`: field evaluations a ray takes through an exact cell beside a
   board's eased edge, by ball steps (f / L, as the engine's march) and by tangent steps (f over
   its slope along the ray). A tangent step's evaluation carries its slope: counted twice."""
import math, random

CELL, REACH = 2.5, 0.354

def reach(L, d):
    return math.inf if L <= 1 else d / math.sqrt(L * L - 1)

def points(L, d, R):
    """Pieces a triangle of circumradius R is cut into before a far point holds each (with a
    tenth of margin)."""
    n = 1
    while R > 0.9 * reach(L, d) and n < 4 ** 6:
        R /= 2
        n *= 4
    return n

print("1. a far point's reach and the points a triangle wants (a side), copy pushed %.3f px" % REACH)
R = CELL * math.sqrt(2) / 2
for L in (1.0, 1.01, 1.03, 1.1, 1.2, 1.5, 2.0, 3.5):
    on_copy = math.ceil((R / (REACH / L)) ** 2)
    print("   L %-5g reach %6.2f px  points from afar %4d   asked on the copy itself about %d"
          % (L, reach(L, REACH), points(L, REACH, R), on_copy))

def eased(r):
    """A board's edge eased to radius r, seen along the edge: matter is x <= 0 and y <= 0, less
    the corner past the arc. Exact distance and its gradient."""
    def f(x, y):
        qx, qy = x + r, y + r
        if qx > 0 and qy > 0:
            d = math.hypot(qx, qy)
            return d - r, (qx / d, qy / d)
        return (x, (1.0, 0.0)) if qx > qy else (y, (0.0, 1.0))
    return f

def ball_march(f, o, d, t1, L=1.0, tol=0.02 * 1.0, cap=34):
    t, n = 0.0, 0
    while n < cap:
        v, _ = f(o[0] + d[0] * t, o[1] + d[1] * t)
        n += 1
        if v <= tol:
            return n
        t += v / L
        if t >= t1:
            return n
    return n

def tangent_march(f, o, d, t1, tol=0.02, cap=34):
    t, n = 0.0, 0
    while n < cap:
        v, g = f(o[0] + d[0] * t, o[1] + d[1] * t)
        n += 2
        if v <= tol:
            return n
        m = g[0] * d[0] + g[1] * d[1]
        if m >= 0:
            return n          # miss_ahead
        t += v / -m           # tangent_step
        if t >= t1:
            return n
    return n

print("2. evaluations a ray through a cell at an eased edge (median, 9 in 10, most), 4,000 rays")
random.seed(7)
for r in (0.5, 1.0, 2.0, 4.0):
    f = eased(r)
    a, b = [], []
    for _ in range(4000):
        ang = random.uniform(-0.45, 0.45) * math.pi          # rays that graze the edge
        d = (math.cos(ang + 0.75 * math.pi), math.sin(ang + 0.75 * math.pi))
        off = random.uniform(-1.0, 1.0)                        # px from the outline
        # start 2 px before the arc's nearest point, pass `off` outside (+) or inside (-) it
        nx, ny = -d[1], d[0]
        if nx + ny < 0:
            nx, ny = -nx, -ny
        c = (-r + r * nx, -r + r * ny)                         # arc point facing the ray's side
        o = (c[0] + nx * off - d[0] * 2.0, c[1] + ny * off - d[1] * 2.0)
        if f(*o)[0] <= 0.02:
            continue
        a.append(ball_march(f, o, d, 4.0))
        b.append(tangent_march(f, o, d, 4.0))
    a.sort(); b.sort()
    q = lambda s, p: s[min(len(s) - 1, int(p * len(s)))]
    print("   radius %.1f px: ball steps %2d %2d %2d   tangent steps %2d %2d %2d"
          % (r, q(a, .5), q(a, .9), a[-1], q(b, .5), q(b, .9), b[-1]))
