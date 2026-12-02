"""Encode polyhedral trees as portable text with Lean verification entry points."""
from pathlib import Path
import argparse,json

def encode(v,records,numerator=1,denominator=None):
    q=denominator or len(v)+1;N=len(v);out=[]
    for rec in records:
        if rec[0]=='split':_,h,i,j=rec;fields=[1,*h,i,j]
        else:
            _,ns,certs=rec;fields=[0,*ns];e=iter(certs)
            for i in range(N):
                for j in range(N):
                    D,cs,r=next(e) if i!=j else (1,[],(q-2*numerator)*v[i]);fields.extend([D,r,len(cs)])
                    for k,c in cs:fields.extend([k,c])
        out.append(' '.join(map(str,fields)))
    return '\n'.join(out)+'\n'

def generate(root,paths,n):
    folder=root/('Four' if n==4 else 'Five');folder.mkdir(parents=True,exist_ok=True)
    imports=[];entries=[]
    for path in sorted(paths):
        v=tuple(map(int,path.stem.split('-')));name='V'+'_'.join(map(str,v));records=json.loads(path.read_text());(folder/(name+'.data')).write_text(encode(v,records));vs='!['+','.join(map(str,v))+']'
        ns='Shifted.PhaseCover.'+('Four' if n==4 else 'Five')+'.'+name;imports.append(ns);entries.append((ns,vs))
        lines=['module','public import Shifted.PhaseCover.Decode','public meta import Shifted.PhaseCover.Decode','@[expose] public section','namespace '+ns,'def speeds : Fin '+str(n)+' → ℕ := '+vs,f'def proofTree : Tree := readTree {n} (include_str "{name}.data")',f'theorem checked : validate speeds (box {n-1}) proofTree=true := by native_decide',f'theorem good : ∀ s : Fin {n} → ℝ,∃ t : ℝ,∀ i,Safe (1/{n+1}) (s i+(speeds i:ℝ)*t) := by',f'  have h := all_phases (d:={n-1}) (v:=speeds) (by decide) proofTree checked',f'  norm_num at h ⊢',f'  exact h','end '+ns]
        (folder/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    print(len(entries),'models',flush=True)
    if n==5 and len(entries)!=163:return
    tag='Four' if n==4 else 'Five';lines=['module']+['public import '+j for j in imports]+['@[expose] public section','namespace Shifted.PhaseCover.'+tag,'def examples : List (Fin '+str(n)+' → ℕ) := ['+','.join(ns+'.speeds' for ns,vs in entries)+']','theorem every_example {v : Fin '+str(n)+' → ℕ} (h : v∈examples) : ∀ s : Fin '+str(n)+' → ℝ,∃ t : ℝ,∀ i,Safe (1/'+str(n+1)+') (s i+(v i:ℝ)*t) := by','  simp only [examples,List.mem_cons,List.not_mem_nil,or_false] at h','  rcases h with '+'|'.join(['rfl']*len(entries))]+['  · exact '+ns+'.good' for ns,_ in entries]+['end Shifted.PhaseCover.'+tag]
    (root/(tag+'Cases.lean')).write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('n',type=int);a=p.parse_args();generate(a.output,a.input.glob('*.json'),a.n)
