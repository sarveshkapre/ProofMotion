"""Regression probes. Requires the local native solver and the saved measurements."""
from solve import *
from copy import deepcopy
import unittest
import story
import screen

class Regressions(unittest.TestCase):
    def setUp(self):
        self.orig=read(D/'before.json')
        self.fixed=read(D/'after.json')
        self.spec=read(T/'drop/physics.json')
        self.bank=read(T/'bank/animation.json')
        self.table=read(T/'bank/physics.json')
        self.track=read(D/'bank.json')['schedule']['paths']
        for path in self.track.values():
            for r in path:
                r.update(x=Qs(r['x']),velocity=Qs(r['velocity']),start=Q(r['start']),end=Q(r['end']))
    def test_the_source_pose_list_is_immutable(self):
        require_frozen()
        self.assertEqual(self.orig['keys'],self.fixed['keys'])
        self.assertEqual(len(self.orig['keys']),7)
        self.assertEqual(len(story.captures()),6217)
    def test_handle_only_repair_on_a_single_bad_span(self):
        plan=drop_plan(self.spec,Recorder())
        self.fixed['spans'][3]=self.orig['spans'][3]
        report,patch=assess_drop(plan,self.fixed,Recorder(),'smoke')
        self.assertEqual([p['span'] for p in patch],[3])
        self.assertEqual([r['span'] for r in report if r['status']=='certified'],[0,1,2,4,5])
    def test_no_edit_for_fixed_input(self):
        r,p=assess_drop(drop_plan(self.spec,Recorder()),self.fixed,Recorder(),'unchanged')
        self.assertEqual((len(r),p),(6,[]))
    def test_wrong_keyframe_needs_a_different_kind_of_edit(self):
        self.orig['spans'][0]['controls'][3][1]='7/10'
        with self.assertRaisesRegex(ValueError,'pose itself'):
            assess_drop(drop_plan(self.spec,Recorder()),self.orig,Recorder(),'pose')
    def test_delayed_event_cannot_be_silently_moved(self):
        self.orig['spans'][0]['duration']='65/100'
        with self.assertRaisesRegex(ValueError,'authored clock'):
            assess_drop(drop_plan(self.spec,Recorder()),self.orig,Recorder(),'time')
    def test_wrong_gravity_axis_is_unsupported(self):
        self.spec['field'][0]=1
        with self.assertRaisesRegex(ValueError,'Unsupported'):
            drop_plan(self.spec,Recorder())
    def test_zero_or_superelastic_coefficient_refused(self):
        for e in [0,'1.01']:
            self.spec['rail']=e
            with self.assertRaisesRegex(ValueError,'Unsupported'):
                drop_plan(self.spec,Recorder())
    def test_irrational_contact_is_not_guessed(self):
        self.spec['bodies'][0]['position'][2]='2'
        with self.assertRaisesRegex(ValueError,'irrational'):
            drop_plan(self.spec,Recorder())
    def test_duplicate_key_refused(self):
        with self.assertRaisesRegex(ValueError,'Duplicate'):
            no_dupes([('x',0),('x',2)])
    def test_rehashed_false_claim_refused(self):
        cert=read(D/'receipts.json')['before_0']
        self.assertEqual(cert['answer']['status'],'violated')
        cert['answer']['status']='certified'
        cert['sha256']=pm.digest({k:v for k,v in cert.items() if k!='sha256'})
        with self.assertRaisesRegex(ValueError,'recomputation'):
            pm.replay(cert)
    def test_discontinuous_artist_track_refused(self):
        self.bank['red'][1][2][0]=Decimal('-0.5')
        with self.assertRaisesRegex(ValueError,'Gapped'):
            analyze_track(self.bank['red'],self.track['red'],Recorder(),'bad')
    def test_changing_an_interior_handle_fails_the_control(self):
        self.bank['ivory'][2][3][1]+=Decimal('0.025')
        case=analyze_track(self.bank['ivory'],self.track['ivory'],Recorder(),'spoof')
        self.assertFalse(case['keep'])
        self.assertGreater(case['velocity_bound_same_phase_mps'],SPEED)
        self.assertGreater(case['position_bound_m'],TOL)
    def test_clock_shift_is_detected(self):
        self.bank['ivory'][1][1]+=Decimal('0.003')
        self.bank['ivory'][2][0]=self.bank['ivory'][1][1]
        case=analyze_track(self.bank['ivory'],self.track['ivory'],Recorder(),'changed')
        self.assertFalse(case['keep'])
        self.assertGreater(case['event_bound_s'],CLOCK)
    def test_interpenetrating_setup_refused(self):
        self.table['bodies'][1]['position']=['-1.5',0,0]
        with self.assertRaisesRegex(ValueError,'overlap'):
            table_plan(self.table,Recorder())
    def test_simultaneous_rails_are_not_ordered_arbitrarily(self):
        # Two simultaneous rail contacts, one per body.
        self.table['bodies'][0].update(position=['-1',0,0],velocity=[-1,0,0])
        self.table['bodies'][1].update(position=[1,0,0],velocity=[1,0,0])
        with self.assertRaisesRegex(ValueError,'Simultaneous'):
            table_plan(self.table,Recorder())
    def test_one_frame_shift_changes_the_movie(self):
        tape=story.captures()
        self.assertEqual(story.clock(story.MAIN+96)[1],768)
        self.assertNotEqual(tape[story.clock(story.MAIN+97)[1]],tape[768])
        self.assertEqual(int(story.clock(312)[1]),768)
        self.assertEqual(int(story.clock(828)[1]),1536)
    def test_pointwise_evidence_is_not_global_evidence(self):
        y=[40000+4000*i+i*i for i in range(98)]
        r=screen.witnesses(y)
        self.assertEqual(len(r['tests']),1)
        self.assertFalse(r['tests'][0]['violation'])
        # Alter a measured point, then undo that alteration.
        i=r['tests'][0]['frames'][1]
        y[i]+=801
        self.assertTrue(screen.witnesses(y)['tests'][0]['violation'])
        y[i]-=1
        self.assertFalse(screen.witnesses(y)['tests'][0]['violation'])
if __name__=='__main__':unittest.main(verbosity=2)
