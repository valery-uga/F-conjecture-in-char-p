from pathlib import Path
from pair import patches
d={(i,j): patches(i,j) for i in range(13) for j in range(i,13)}
assert sum(map(len,d.values())) == 333
assert all(p[0] != 13 for data in d.values() for _,p in data)
def cert(i,j):
    A=[[] for _ in range(4)]
    for (b,(a,k,z)),w in sorted(d[i,j].items()):
        A[b].append(f'({hex(w)},{a},{k},{str(z).lower()})')
    l=','.join('['+',\n  '.join(L)+']' for L in A)
    return f'''def c{i}_{j} : Cert := ⟨{l}⟩
theorem t{i}_{j} : check D {i} {j} c{i}_{j} = true := by decide +kernel
'''
pre='''set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two
'''
post='\nend FP.Two\n'
data='''import TwoOrbits
import TwoTest
import Mathlib.Tactic.FinCases
'''+pre+'def D : Table := !['+', '.join('R'+str(i) for i in range(13))+']\n'+'''
theorem valid : ∀ i, (D i).ok P Q := by
  intro i
  fin_cases i
'''+''.join('  · exact ok'+str(i)+'\n' for i in range(13))+'''
theorem radii : ∀ i, 6 ≤ (D i).r ∧ (D i).r ≤ 33 := by decide +kernel
'''
Path("TwoData.lean").write_text(data+post)
for i in range(13):
    s='import TwoData\n'+pre+'\n'.join(cert(i,j) for j in range(i,13))
    s+=f'''\ntheorem row{i} (j : I) (hj : {i} ≤ j) : ∃ c, check D {i} j c = true := by
  fin_cases j
'''
    s+=''.join('  · exact ⟨_,t'+str(i)+'_'+str(j)+'⟩\n' if j>=i else '  · exact absurd hj (by decide)\n' for j in range(13))
    Path(f"TwoCase{i:02}.lean").write_text(s+post)
Path('TwoAll.lean').write_text(''.join(f'import TwoCase{i:02}\n' for i in range(13))+pre+'''
theorem certificates (i j : I) (h : i ≤ j) : ∃ c, check D i j c = true := by
  fin_cases i
'''+''.join(f'  · exact row{i} j h\n' for i in range(13))+post)
