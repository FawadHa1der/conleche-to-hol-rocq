from pathlib import Path
import re,json,hashlib
R=Path(__file__).resolve().parents[3];H=R/'port/hol-light'
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--output');args=ap.parse_args()
pins={'port/hol-light/source_projection_available_entry_checked.ml': '2ef15e5775703ab8ac92c083d47f5d0b306884953c6e0168b6c8399abdd805b8', 'port/hol-light/source_projection_available_checked_witness.ml': '69d0f906a11432ee512c853de9cece73df1b70668701bc29b5bfeed7b560f9ba', 'port/hol-light/source_projection_checked_body.ml': '884f2cc12918239879696ad7a19db326cdaa8dd325cf9fe4ce882b5aee1d6046', 'port/hol-light/source_table_type_laws.ml': '3c5c250711545d97c6b6b8cf12e155c47b680c958366c8bce56fab0b49821494', 'port/hol-light/source_projection_native_static.ml': 'ec4c836f1f67017ff54b362a30349de4b037f0305514b62fcad800c09a0c4c20', 'port/hol-light/source_projection_checked_parts.ml': '9186d28a2b534e5ff21738f750ac5eec10bc011de6cf0e2818481040d19f3fda', 'port/hol-light/source_projection_native_witness.ml': '801c1158b9eeb4462712ce09814bf447b2bcb7e09567b9d3436f6dff602e8c4a', 'port/hol-light/source_container_history_services.ml': '2a4e50b96d16c8d475c439f8a687f0d36d779c74fc554574e54b554c528a3257'}
for p,h in pins.items():assert hashlib.sha256((R/p).read_bytes()).hexdigest()==h,(p,'source changed')
def quoted(n,th):
 s=(H/(n+'.ml')).read_text();m=re.search(r'let '+th+r' = (?:prove|new_definition)\s*(?:\(\s*)?`(.*?)`',s,re.S);assert m;return m[1]
def split_top(s,t):
 depth=0;at=[];i=0
 while i<len(s):
  if depth==0 and s.startswith(t,i):at.append(i);i+=len(t);continue
  if s[i] in '([':depth+=1
  elif s[i] in ')]':depth-=1
  assert depth>=0
  i+=1
 assert depth==0
 start=0;res=[]
 for p in at:res.append(s[start:p].strip());start=p+len(t)
 res.append(s[start:].strip());return res

def strip_quant(s):
 assert s.strip()[0]in '!?';parts=split_top(s,'.');return parts[0][1:].split(),'.'.join(parts[1:])

def norm(s):
 s=re.sub(r'\(([A-Za-z_][A-Za-z0-9_]*):[^()]*\)',r'\1',s)
 return re.sub(r'\s+','',s)
def subst(s,m):return re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',lambda x:m.get(x[0],x[0]),s)
entry=quoted('source_projection_available_entry_checked','SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED');wit=quoted('source_projection_available_checked_witness','SOURCE_AVAILABLE_PROJECTION_CHECKED_WITNESS');body=quoted('source_projection_checked_body','SOURCE_CHECKED_PROJECTION_LITERAL_BODY');law=quoted('source_table_type_laws','SOURCE_TYPE_ENTRY_LAW')
e_vars,e=strip_quant(entry);e_ant,e_con=split_top(e,'==>');w_vars,w=strip_quant(wit);w_ant,w_con=split_top(w,'==>');b_vars,b=strip_quant(body);b_ant,b_con=split_top(b,'==>')
_,lawrhs=split_top(law,'<=>');_,lawrhs=strip_quant(lawrhs);lawant,lawcon=split_top(lawrhs,'==>');lawant=subst(lawant,{'sn':'n','ps':'values'});lawcon=subst(lawcon,{'sn':'n','ps':'values'})
outer=split_top(e_ant,'/\\');intro=split_top(lawant,'/\\');context={norm(x):('entry_antecedent',x)for x in outer};context.update({norm(x):('unfolded_type_entry_law_antecedent',x)for x in intro})
rows=[]
for x in split_top(w_ant,'/\\'):
 k=norm(x);rows.append({'premise':x,'in_context':k in context,'provider':context.get(k)})
_,outputs=strip_quant(w_con);outclauses=split_top(outputs,'/\\');context.update({norm(x):('checked_witness_output',x)for x in outclauses})
inst={'cval':'checkval','env':'checkEnv','nextval':'cval','target':'env','r':'(source_core mode)','t':'n','ctorTail':'tail','sorts':'(SND checked)','idxs':'(source_drop np(getAppArgs body))'}
bant=subst(b_ant,inst);bcon=subst(b_con,inst);bodyrows=[]
for x in split_top(bant,'/\\'):
 k=norm(x);bodyrows.append({'premise':x,'in_context':k in context,'provider':context.get(k)})

initial=dict(witness_premises=rows,body_premises=bodyrows,body_conclusion_exact_after_substitution=norm(bcon)==norm(lawcon),body_conclusion=bcon,entry_law_conclusion=lawcon,scope='Textual typed-variable normalization and explicit simultaneous substitution only; not a HOL execution/alpha-conversion/proof acceptance.')
# Inspect upstream native metadata/witness applications against the actual
# accepted-entry context; every newly admitted equality must be present in the
# preserved witness proof body and derived there from the existing inputs.
stat=quoted('source_projection_native_static','SOURCE_LFP_PROJECTION_NATIVE_STATIC');sv,stat=strip_quant(stat);sa,sc=split_top(stat,'==>')
wp=quoted('source_projection_checked_parts','SOURCE_SUM_CTOR_PROJECTION_PARTS');pv,wp=strip_quant(wp);pa,pc=split_top(wp,'==>')
nw=quoted('source_projection_native_witness','SOURCE_LFP_PROJECTION_NATIVE_WITNESS');nv,nw=strip_quant(nw);na,nc=split_top(nw,'==>')
service=quoted('source_container_history_services','SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE');cv,service=strip_quant(service);ca,cc=split_top(service,'==>')
ctx={norm(x):('witness_antecedent',x)for x in split_top(w_ant,'/\\')}
staticrows=[{'premise':x,'in_context':norm(x)in ctx,'provider':ctx.get(norm(x))}for x in split_top(sa,'/\\')]
assert all(x['in_context']for x in staticrows)
ctx.update({norm(x):('native_static_output',x)for x in split_top(sc,'/\\')})
pm={'r':'(source_core mode)','env':'checkEnv','t':'n','pvs':'vars'}
partsant=subst(pa,pm);assert norm(partsant)in ctx
_,partsout=strip_quant(subst(pc,pm));ctx.update({norm(x):('actual_checked_parts_output',x)for x in split_top(partsout,'/\\')})
derived='LENGTH(us:klevel list)=LENGTH(source_lfpLparams D) /\\ LENGTH(values:V list)=np'
wtext=(H/'source_projection_available_checked_witness.ml').read_text();assert '`'+derived+'`'in wtext
assert 'STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC]'in wtext
ctx.update({norm(x):('derived_by_the_two_existing_parameter_equalities',x)for x in split_top(derived,'/\\')})
na=subst(na,{'rawps':'ps','rawfs':'fs'});nativerows=[{'premise':x,'in_context':norm(x)in ctx,'provider':ctx.get(norm(x))}for x in split_top(na,'/\\')]
serviceant=subst(ca,{'cval':'checkval','env':'checkEnv','phi':'(Level_substFn phi(source_pe_levelparams entry)us)'})
servicerows=[{'premise':x,'in_context':norm(x)in ctx,'provider':ctx.get(norm(x))}for x in split_top(serviceant,'/\\')]

# Corroborate actual SPECL instantiations, rather than merely trusting a mapping.
def arg_norm(s):
 s=re.sub(r'^([A-Za-z_][A-Za-z0-9_]*):.*$',r'\1',s.strip());s=norm(s)
 while s.startswith('(')and s.endswith(')'):
  if len(split_top(s[1:-1],'|UNUSED|'))!=1:break
  depth=0;outer=True
  for i,c in enumerate(s):
   if c=='(':depth+=1
   elif c==')':depth-=1
   if depth==0 and i!=len(s)-1:outer=False;break
  if not outer:break
  s=s[1:-1]
 return s

def verify_specl(filename,th,variables,mapping):
 text=(H/(filename+'.ml')).read_text();m=re.search(r'MP_TAC\(SPECL\[(.*?)\]\s*'+th+r'\)',text,re.S);assert m,(filename,th)
 # A non-greedy search can start at a preceding application; retain only the
 # final SPECL opener before this exact theorem binding.
 payload=m[1].rsplit('MP_TAC(SPECL[',1)[-1]
 args=re.findall(r'`([^`]+)`',payload);assert len(args)==len(variables),(th,len(args),len(variables))
 for v,arg in zip(variables,args):assert arg_norm(arg)==arg_norm(mapping.get(v,v)),(th,v,arg,mapping.get(v,v))
 return {'theorem':th,'argument_count':len(args),'actual_arguments':args,'variables':variables,'simultaneous_substitution':mapping}
specls=[verify_specl('source_projection_available_entry_checked','SOURCE_AVAILABLE_PROJECTION_CHECKED_WITNESS',w_vars,{}),verify_specl('source_projection_available_entry_checked','SOURCE_CHECKED_PROJECTION_LITERAL_BODY',b_vars,inst),verify_specl('source_projection_available_checked_witness','SOURCE_LFP_PROJECTION_NATIVE_STATIC',sv,{}),verify_specl('source_projection_available_checked_witness','SOURCE_SUM_CTOR_PROJECTION_PARTS',pv,{'r':'source_core mode','env':'checkEnv','t':'n'}),verify_specl('source_projection_available_checked_witness','SOURCE_LFP_PROJECTION_NATIVE_WITNESS',nv,{'rawps':'ps','rawfs':'fs'})]
assert all(x['in_context']for x in rows+bodyrows+staticrows+nativerows+servicerows)and norm(bcon)==norm(lawcon)
j=initial;j.update(native_static_premises=staticrows,native_carrier_witness_premises=nativerows,actual_parts_single_premise=partsant,available_history_service_premises=servicerows,actual_specl_arguments_verified=specls,extra_semantic_assumptions_introduced=[],proof_or_compiler_execution=False)
j.update(status='actual_available_entry_source_context_audit_passed_not_kernel_checked',reviewer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),source_pins=pins,source_count=len(pins),premise_counts=dict(entry_to_witness=len(rows),entry_to_checked_body=len(bodyrows),native_static=len(staticrows),native_carrier=len(nativerows),available_history_service=len(servicerows),actual_checked_parts=1),untested='HOL type inference, tactic execution and final theorem hypothesis/free-variable closure are unobserved. This source audit verifies exact quotations, actual SPECL substitutions and premise provenance using explicit textual normalization only. Frozen proof bodies are not changed.',native_history_seam='AvailableHistory is required only in checking environment checkEnv/checkval. Core services are obtained there at the same substituted levels. Native datum/carrier records and fitted raw telescope live in target env/cval, connected by the explicit GradedTransfer premise. No full history of the temporary former environment or target projection-typing callback is introduced.')
text=json.dumps(j,indent=2)+'\n'
if args.output:
 out=Path(args.output);assert not out.exists();out.write_text(text)
print(text,end='')
