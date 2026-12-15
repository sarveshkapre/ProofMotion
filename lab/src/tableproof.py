"""Emit closed Lean proofs for the entire two-second blind take."""
from prove import *
def tup(args):return '⟨'+','.join(args)+'⟩'
def state(x,v):return tup([tup(map(R,x)),tup(map(R,v))])
def pair(x,v):return tup([state(a,b) for a,b in zip(x,v,strict=True)])
def spans(src,axis):
    parts=[]
    for st,en,*p in src:
        a,b=Q(st),Q(en)
        check(len(p)==4 and b>a,'Bad span')
        parts.append(tup([R(a),R(b),cubic([[(b-a)*i/3,Q(v[axis])] for i,v in enumerate(p)])]))
    return fmt(parts)
def main():
    require_frozen()
    phys=read(T/'bank/physics.json')
    raw=read(T/'bank/animation.json')
    bank=read(D/'bank.json')
    check(atom(analyze_bank(Recorder()))==bank,'Regenerate the independent reference')
    base=bank['schedule']
    a,b=phys['bodies']
    props=[Q(v[1]) for v in phys['walls']]
    check(all(Q(x)==-Q(y) for x,y in phys['walls']),'Expected symmetrical walls')
    board=tup(map(R,props+[a['radius'],b['radius'],a['mass'],b['mass'],phys['coefficient'],phys['rail']]))
    init=pair([a['position'],b['position']],[a['velocity'],b['velocity']])
    out=['import MotionLab.Table','open ProofMotion MotionLab MotionLab.Table',
      'namespace BankShot','set_option maxHeartbeats 65000000','set_option maxRecDepth 20000',
      'def board : Board := '+board,
      'def first : Pair := '+init,
      'def duration : Rat := '+R(phys['duration']),
      'def accuracy : Rat := '+R(Q(1,10**11))] # 10 picometres for the ideal coordinates
    push=out.append
    for i,p in enumerate(base['rounds']):
        check(p['event'] in ['rail','pair','end'] and p['index'] in (0,1) and p['axis'] in (0,1),'Unexpected event')
        event={'rail':'.rail '+str(bool(p['index'])).lower()+' '+str(bool(p['axis'])).lower(),
               'pair':'.collision','end':'.finish'}[p['event']]
        push(f'def m{i} : Leg := '+tup([R(p['at']),R(p['dt']),pair(p['x'],p['v']),pair(p['end'],p['out']),event]))
    check([p['event'] for p in base['rounds']]==['pair','rail','rail','rail','end'],'Wrong contact order')
    push('def reference : List Leg := [m0,m1,m2,m3,m4]')
    push('theorem parameters : board.valid = true := by decide +kernel')
    push('theorem history : follows board reference 0 duration first = true := by decide +kernel')
    push('theorem safe : ∀ p ∈ reference, p.Safe board ∧ p.response board = true := (coherent history).1')
    push('def c := m0.pairImpact board')
    push('theorem collision : BounceSpec first.a first.b 0 board.ra board.rb board.ma board.mb board.disc m0.dt c := bounce_spec (by decide +kernel)')
    push('theorem momentum : V3.scale c.massA c.outA + V3.scale c.massB c.outB =\n'
         '    V3.scale c.massA c.va + V3.scale c.massB c.vb := Impact.momentum collision.constraints')
    push('theorem energy : c.kinetic c.outA c.outB ≤ c.kinetic c.va c.vb := Impact.passive collision.constraints')
    push('theorem first_hit : ∀ t : ℝ, t < m0.dt → ((board.ra:ℝ)+board.rb)^2 <\n'
         '    ((first.a.flow 0).path t).dist2 ((first.b.flow 0).path t) := collision.first_contact')
    names=['parameters','history','safe','collision','momentum','energy','first_hit']
    push('def joined : List Span → Bool\n'
         '  | [] => true\n  | [_] => true\n  | p::q::rest => decide (p.curve.d.pos = q.curve.a.pos) && joined (q::rest)')
    for tag,second in [('red','false'),('ivory','true')]:
        for i,k in enumerate('xy'):
            lab=tag+'_'+k
            push(f'def {lab} : List Span := {spans(raw[tag],i)}')
            push(f'theorem key_{lab} : joined {lab} = true := by decide +kernel')
            push(f'theorem fit_{lab} : Tracks {lab} reference {second} .{k} duration accuracy :=\n'
                 f'  tracks history (by decide +kernel)')
            names.extend(['key_'+lab,'fit_'+lab])
    for k in names:push('#print axioms '+k)
    push('end BankShot')
    (D/'BankShot.lean').write_text('\n'.join(out)+'\n')
    run_lean('BankShot',['BankShot.'+k for k in names])
if __name__=='__main__':main()
