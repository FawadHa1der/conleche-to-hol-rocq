"""Source-only tactic/context scrutiny; no compiler, tactic execution or proof acceptance."""
from pathlib import Path
import json,hashlib,re,subprocess,sys,argparse
R=Path(__file__).resolve().parents[3];H=R/'port/hol-light';L=R/'port/verification/logs';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
p=L/'hol-forward-available-entry-context-review-v1.py';assert sha(p)=='07d7e3b4991565860a71557809cda76132e6e539c0d99516c44b621467d8c069'
audit=json.loads(subprocess.check_output([sys.executable,str(p)],text=True,timeout=30));assert audit==json.loads((L/'hol-forward-available-entry-context-review-v1.json').read_text())
files=['source_context_exact.ml','source_projection_available_checked_witness.ml','source_projection_available_entry_checked.ml'];texts={n:(H/n).read_text()for n in files};pins={str(H/n):sha(H/n)for n in files};helper=texts[files[0]];wit=texts[files[1]];entry=texts[files[2]]
assert 'try snd(List.find(fun(_,th)->aconv(concl th)tm)asl)'in helper and 'with Not_found -> failwith'in helper
assert 'build(source_context_theorem goal)goal'in helper
assert all(not re.search(r'\bASSUME\s+`|\bnew_axiom\b|\bmk_thm\b|\bnew_definition\b',s)for s in texts.values())
assert helper.count('ABBREV_TAC tm THEN SUBGOAL_THEN tm ASSUME_TAC')==1
assert all('source_context_abbrev'not in s for s in [wit,entry]),'First cohort must not claim the unused abbreviation helper was exercised'
contexts=re.findall(r'source_assumption `([^`]+)`',wit);assert len(contexts)==5
assert contexts[0]==contexts[2]=='source_pe_levelparams entry=source_lfpLparams D'
assert contexts[1].strip().startswith('source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)')
assert contexts[3]=='major=source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m 0 xs'
assert contexts[4]=='!psi. source_lfpLevel D psi=Level_eval psi s'
assert wit.count('REWRITE_RULE[GSYM(source_assumption')==2 and 'ACCEPT_TAC(SPEC `Level_substFn phi(source_pe_levelparams entry)us`'in wit
# Actual existential names and explicit sorts match producer order. No body/vars swaps.
expected=['ps:kexpr list','fs:kexpr list','result:kexpr','vars:kexpr list','tail:kexpr','fvs:kexpr list','body:kexpr']
for txt,names in [(wit,expected),(entry,expected+['xs:V list'])]:
 block=txt[txt.index('DISCH_THEN(X_CHOOSE_THEN'):];found=re.findall(r'X_CHOOSE_THEN `([^`]+)`',block)[:len(names)];assert found==names,(found,names)
assert re.findall(r'MAP_EVERY X_GEN_TAC\[(.*?)\]',entry,re.S)==['`phi:kname->num`;`us:klevel list`;`values:V list`;`major:V`;`rho:num->V`']
for s in [wit,entry]:assert 'if hyp th<>[] || frees(concl th)<>[] then failwith'in s
# Exact prior accepted-input contract; only theorem binding/body differs.
orig=(H/'source_projection_available_entry.ml').read_text();quote=lambda s:re.search(r'let \w+ = prove\s*\(\s*`(.*?)`',s,re.S)[1]
assert re.sub(r'\s+','',quote(entry))==re.sub(r'\s+','',quote(orig));pins[str(H/'source_projection_available_entry.ml')]=sha(H/'source_projection_available_entry.ml')
core=R/'.proof-native/hol-small-prefix-v1/inputs/usr/share/hol-light/hol_fast_inlined.ml';ct=core.read_text();assert 'if exists (fun a -> aconv tm (concl(snd a))) asl then ALL_TAC g'in ct
assert 'let eq = mk_eq(rs,v) in'in ct and 'ASSUME_TAC th)\n     th3 gl'in ct
result=dict(status='first_available_cohort_source_tactic_context_review_passed_uncompiled_unsealed',reviewer_sha256=sha(__file__),source_pins=pins,upstream_exact_context_review_sha256=sha(L/'hol-forward-available-entry-context-review-v1.json'),actual_core_source_sha256=sha(core),cohort_units=['Source_context_exact','Source_projection_available_checked_witness','Source_projection_available_entry_checked'],theorem_exports=2,context_helper_definitions=3,actual_context_reads=contexts,existential_types_and_order_checked=True,entry_type_law_five_introduction_types_checked=True,entry_statement_identical_to_original=True,source_target_environment_seam='AvailableHistory/checkval/checkEnv supplies only source_core callsSound; carrier and raw fit remain target cval/env; GradedTransfer is the existing explicit bridge.',tactic_findings=['FIRST_ASSUM ACCEPT_TAC is used only after conjunct assumptions/producer outputs are introduced.','Two GSYM rewrites use the actual local level-parameter equality; the raw fit and major equalities come from the instantiated native-witness output.','SPEC for level equality uses the actual quantified antecedent at the same Level_substFn.','The one ASM_MESON_TAC[] derives two length equalities from existing entry metadata; no semantic callback is supplied.','source_context_abbrev is unused by these two proofs; its general function-abbreviation behavior is not certified by this cohort.'],new_semantic_premises=[],known_source_typing_or_context_failure_found=False,unobserved=['OCaml and HOL quotation type inference','HOL tactic execution including local equality search','final kernel theorem hyp/frees checks'],required_compile_environment='Retain original Hol_loader/Hol_fast compiler opens, source source-open dependencies, and exact six restored providers; static import lists do not replace actual compiled required-global/CRC admission.',no_compiler_proof_fifo_or_parent_action=True)
ap=argparse.ArgumentParser();ap.add_argument('--output');a=ap.parse_args();s=json.dumps(result,indent=2)+'\n'
if a.output:
 out=Path(a.output);assert not out.exists();out.write_text(s)
print(s,end='')
