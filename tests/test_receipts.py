"""All public operations accept typed request-bound receipts."""
import copy,unittest,json,pm
from tools.check_receipts import requests

class Receipts(unittest.TestCase):
    def test_supported_templates(self):
        ops=set()
        for item in requests():
            c=pm.receipt(item)
            r=pm.replay(c,item)
            self.assertTrue(r['matched'] and not r['kernel'])
            self.assertEqual(r['op'],item['op'])
            src=pm.theorem_file(c)
            self.assertIn('theorem checked',src)
            self.assertIn('theorem continuous',src)
            self.assertNotIn('sorry',src)
            self.assertNotIn('native_decide',src)
            ops.add(item['op'])
        self.assertEqual(ops,set(pm.OPS))

    def test_rehashed_substitution(self):
        req=pm.load(pm.ROOT/'examples/graze.json')
        cert=pm.receipt(req)
        for change in [{'status':'clear'},{**cert['answer'],'upper':'0'},{**cert['answer'],'code':'rfl'}]:
            forged=copy.deepcopy(cert)
            forged['answer']=change
            forged['sha256']=pm.digest({k:v for k,v in forged.items() if k!='sha256'})
            with self.assertRaises(pm.Invalid):pm.replay(forged,req,True)
        with self.assertRaises(pm.Invalid):pm.replay(cert,{**req,'bits':25})
        with self.assertRaises(pm.Invalid):pm.replay({**cert,'format':'proofmotion/answer/2'},req)

    def test_axiom_filter(self):
        ns='ProofMotion.Receipt'
        ok=f"'{ns}.checked' depends on axioms: [propext]\n'{ns}.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        self.assertTrue(pm.audit_messages(ok,ns))
        for extra in ['sorryAx','Lean.ofReduceBool','unsound']:
            self.assertFalse(pm.audit_messages(ok.replace('Quot.sound',extra),ns))
        for msg in ['',ok+'warning: x',ok.replace('continuous','x'),ok.replace('ProofMotion','Other')]:
            self.assertFalse(pm.audit_messages(msg,ns))
        for payload in ['#check Nat','0) := by sorry','3/5\nimport Bad',True,1.1]:
            with self.assertRaises(pm.Invalid):pm.lean_rat(payload)

if __name__=='__main__':unittest.main()
