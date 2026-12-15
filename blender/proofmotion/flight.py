# SPDX-License-Identifier: GPL-3.0-or-later
"""Portable counterpart of Flow.aim, Flow.release and Cubic.assess."""
from fractions import Fraction as Q
from math import dist, isfinite

def solve(p, q, v, g, duration, pin_p, pin_v):
    if duration <= 0:
        raise ValueError("Arrival must follow release")
    if not pin_p and not pin_v:
        raise ValueError("Lock the start or the velocity")
    if not all(isfinite(x) for vector in (p, q, v, g) for x in vector):
        raise ValueError("Use finite coordinates")
    p, q, v, g = (tuple(map(Q, vector)) for vector in (p, q, v, g))
    t = Q(duration)
    if not pin_v:
        v = tuple((y-x)/t-a*t/2 for x,y,a in zip(p,q,g))
    if not pin_p:
        p = tuple(y-u*t-a*t*t/2 for y,u,a in zip(q,v,g))
    end = at(p,v,g,t)
    if end != q:
        raise ValueError(f"Locks miss by {dist(end,q):.5g} m. Unlock one")
    return p, v, g

def at(p, v, g, t):
    return tuple(x+u*t+a*t*t/2 for x,u,a in zip(p,v,g))

def request(curve, axis, law, start, end, rate, tol):
    if (curve.mute or curve.modifiers or curve.sampled_points or not curve.is_valid
            or (curve.group and curve.group.mute) or len(curve.keyframe_points) != 2):
        raise ValueError("Need two active unmodified keys per axis")
    a,b = curve.keyframe_points
    if a.interpolation != 'BEZIER' or a.co.x != start or b.co.x != end:
        raise ValueError("Check Bézier interpolation and frame range")
    points = (a.co, a.handle_right, b.handle_left, b.co)
    if not start <= points[1].x <= points[2].x <= end:
        raise ValueError("Crossing time handles")
    x,u,g = (str(z[axis]) for z in law)
    return dict(op="curve",position=x,velocity=u,acceleration=g,
                tolerance=str(tol),duration=str((end-start)/rate),
                controls=[[str((Q(pt.x)-start)/rate),str(Q(pt.y))] for pt in points])

def assess(req):
    p,v,g,tol = (Q(req[k]) for k in ("position","velocity","acceleration","tolerance"))
    a,b,c,d = [tuple(map(Q, pt)) for pt in req["controls"]]
    def e(i,j):
        t,x=i
        s,y=j
        return (x+y-v*(t+s)-g*t*s)/2-p
    controls = [e(a,a), e(a,b), (2*e(a,c)+3*e(b,b))/5, (e(a,d)+9*e(b,c))/10,
                (2*e(b,d)+3*e(c,c))/5, e(c,d), e(d,d)]
    bound = max(map(abs, controls))
    if bound <= tol:
        return "certified", bound
    for u in (0,1,Q(1,2),Q(1,4),Q(3,4),Q(1,6),Q(5,6)):
        row = controls
        while len(row)>1:
            row = [(1-u)*x+u*y for x,y in zip(row,row[1:])]
        if abs(row[0]) > tol:
            return "violated", bound
    return "unresolved", bound
