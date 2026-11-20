#!/usr/bin/env python3
"""Hash-bound exact let/projection wrappers and full physical apply_expr composition."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in ['intern_letE','intern_proj']}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()}))
 header=(ROOT/'rocq/AguaLFrontApplyTripleStores.v').read_text().split('Module AguaLFrontApplyTripleStores.')[0]
 text=header+f'''From ConLeche Require Import AguaLFrontApplyTripleStores AguaCheckerFrontMkLetProjActual AguaCheckerLetProjStorageActual
 AguaCheckerSourceProgram AguaCheckerSourcePart013 {parts}
 AguaCheckerFrontExpression AguaCheckerFrontExpressionChildren AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerFrontExprIdEffects.
Import AguaLFrontApplyTripleStores.
'''
 for stem,kind,pb,sb in [('letE','TLet',469762048,2617245696),('proj','TProj',603979776,2751463424)]:
  name='intern_'+stem;idx=ids[name]
  text+=f'''Theorem checker_{name}_triple_definition:AguaCheckerSourceFn{idx:04d}=exactTripleIntern {kind} "{stem}_find" "{stem}_push"(W {pb})(W {sb}).
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_triple_lookup:lookup AguaCheckerSourceProgram "{name}"=Some(exactTripleIntern {kind} "{stem}_find" "{stem}_push"(W {pb})(W {sb})).
Proof. rewrite <-checker_{name}_triple_definition;vm_compute;reflexivity. Qed.
'''
 text+=r'''Definition checkerTripleRest kind:=match kind with TLet=>tl checker_mk_let_actual_prefix|TProj=>tl checker_mk_proj_actual_prefix end.
Definition checkerTripleUpdate kind:=match kind with TLet=>checker_mk_let_actual_update|TProj=>checker_mk_proj_actual_update end.
Theorem checker_triple_prefix_safe kind:forallb(readPrefixSafeb[0%nat;1%nat;2%nat]"der_b")(mkTripleGuard kind::checkerTripleRest kind)=true.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Theorem checker_triple_update_safe kind:metadataSafeb(tripleMetadataColumn kind)(tripleMkKeep kind)"der_b"(checkerTripleUpdate kind)=true.
Proof. destruct kind;[exact checker_mk_let_actual_metadata_safe|exact checker_mk_proj_actual_metadata_safe]. Qed.
Theorem checker_triple_mk_lookup kind:lookup AguaCheckerSourceProgram(tripleName kind "mk_let" "mk_proj")=
 Some(exactMkTriple(tripleMkTotal kind)(mkTripleGuard kind::checkerTripleRest kind)
 (tripleName kind "intern_letE" "intern_proj")(tripleMkKeep kind)(checkerTripleUpdate kind)).
Proof. destruct kind;[exact checker_mk_let_actual_lookup|exact checker_mk_proj_actual_lookup]. Qed.
Theorem checker_triple_intern_lookup kind:lookup AguaCheckerSourceProgram(tripleName kind "intern_letE" "intern_proj")=
 Some(exactTripleIntern kind(tripleName kind "letE_find" "proj_find")(tripleName kind "letE_push" "proj_push")(triplePersistentBase kind)(tripleScratchBase kind)).
Proof. destruct kind;[exact checker_intern_letE_triple_lookup|exact checker_intern_proj_triple_lookup]. Qed.
Theorem checker_triple_find_lookup kind:lookup AguaCheckerSourceProgram(tripleName kind "letE_find" "proj_find")=Some(exactTripleFind kind).
Proof. destruct kind;[exact checker_letE_find_triple_lookup|exact checker_proj_find_triple_lookup]. Qed.
Theorem checker_triple_push_lookup kind:lookup AguaCheckerSourceProgram(tripleName kind "letE_push" "proj_push")=Some(completeTriplePush kind).
Proof. destruct kind;[exact checker_letE_push_triple_lookup|exact checker_proj_push_triple_lookup]. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_triple_stores kind graph fuel s index a b c returned final:
 ExprObserved graph(heap s)->TripleExprStores graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[tripleSourceTag kind;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\index<>W 18446744073709551615 /\
 a<>W 18446744073709551615 /\b<>W 18446744073709551615 /\c<>W 18446744073709551615 /\
 exists graph' av bv cv value getFuel,TripleSourceReads kind AguaCheckerSourceProgram getFuel "name_get" "expr_get" s a b c av bv cv /\
 ExprObserved graph'(heap final) /\TripleExprStores graph'(heap final) /\ExprViewsExtend graph graph' /\
 physicalExprView(heap final)value=Some(tripleExprNode kind av bv cv) /\
 exists putFuel built writeValues,ExtraConstructorFrame(tripleExprConstructor kind)(tripleMetadataColumn kind)(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Stores Run;exact(apply_triple_stores kind graph AguaCheckerSourceProgram checkerFrontExprIdCalls fuel
 AguaCheckerSourceFn0421(checkerTripleRest kind)(checkerTripleUpdate kind)s index a b c returned final
 Observed Stores checker_apply_expr_lookup checker_expr_fresh_lookup checker_esp_find_lookup checker_expr_get_lookup
 checker_name_get_lookup checker_nsp_find_lookup checker_expr_node_lookup checker_node_let_lookup checker_node_proj_lookup
 checker_triple_der_b_lookup checker_triple_der_b_read_only(checker_triple_prefix_safe kind)(checker_triple_update_safe kind)
 (checker_triple_mk_lookup kind)(checker_triple_intern_lookup kind)(checker_triple_find_lookup kind)(checker_triple_push_lookup kind)
 checker_front_expr_id_closed ltac:(vm_compute;reflexivity)Run).
Qed.
Print Assumptions checker_apply_triple_stores.
'''
 args.output.mkdir(parents=True,exist_ok=True);target=args.output/'AguaCheckerFrontLetProjObserved.v'
 if target.exists():raise ValueError('refusing overwrite '+str(target))
 target.write_text(text);print('Generated actual let/projection interner and wrapper physical composition.')
if __name__=='__main__':main()
