"""The portable solver and the compiled Lean checker must agree."""
from fractions import Fraction as Q
import importlib.util
import random
import unittest

import pm

spec=importlib.util.spec_from_file_location("flight",pm.ROOT/"blender"/"proofmotion"/"flight.py")
flight=importlib.util.module_from_spec(spec)
spec.loader.exec_module(flight)

class BlenderFlight(unittest.TestCase):
    def test_timed_targets_in_all_axes(self):
        rng=random.Random(1911)
        for _ in range(100):
            p,q,g=([Q(rng.randint(-12,12),7) for j in range(3)] for i in range(3))
            t=Q(rng.randint(1,100)*1001,30000)
            law=flight.solve(p,q,[0]*3,g,t,True,False)
            self.assertEqual(flight.at(*law,t),tuple(q))
            self.assertEqual(flight.solve([0]*3,q,law[1],g,t,False,True),law)
            self.assertEqual(flight.solve(p,q,law[1],g,t,True,True),law)

    def test_reject_bad_locks_and_time(self):
        for dt,a,b in [(0,True,False),(-1,False,True),(1,False,False),(1,True,True)]:
            with self.assertRaises(ValueError):
                flight.solve([0]*3,[1]*3,[0]*3,[0]*3,dt,a,b)

    def test_parity(self):
        rng=random.Random(422)
        for template in ('physical','eased'):
            base=pm.load(pm.ROOT/f'examples/{template}.json')
            for i in range(16):
                req=dict(base)
                if i:
                    ctrl=[list(row) for row in req['controls']]
                    ctrl[1][1]=str(Q(ctrl[1][1])+Q(rng.randint(-100,100),10000))
                    req['controls']=ctrl
                    req['tolerance']=str(Q(rng.randint(0,100),15000))
                answer=pm.run(req)
                self.assertEqual(flight.assess(req),(answer['status'],Q(answer['bound'])))
