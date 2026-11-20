(** Recover the actual selected arena invocation from a successful complete
    apply_rec execution. No successful child invocation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecExecution.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecChild.
Definition applyRecChild p k strName numName levelName tag index a b c s:=
 if U tag=?1 then invoke p k strName[index;a;b;c]s else
 if U tag=?2 then invoke p k numName[index;a;b]s else
 invoke p k levelName[index;sub tag(W 2);a;b]s.
Lemma ignored_result result values final:ignoreValues result=Ok(values,final)->
 values=[W 0] /\ exists child,result=Ok(child,final).
Proof. destruct result as[[child after]|error];cbn[ignoreValues];intro Run;try discriminate;injection Run as Values State;subst;split;[reflexivity|eauto]. Qed.
Theorem apply_rec_child p fuel name strName numName levelName s tag index a b c values final:
 lookup p name=Some(exactApplyRec strName numName levelName)->U tag<>0->U tag<>7->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(values,final)->
 values=[W 0] /\ exists child,applyRecChild p(exec p fuel)strName numName levelName tag index a b c s=Ok(child,final).
Proof.
 intros Lookup Nonzero Nonmeta Run;rewrite(apply_rec_invoke p fuel name strName numName levelName s tag index a b c Lookup)in Run.
 unfold applyRecRun in Run;rewrite(proj2(Z.eqb_neq _ _)Nonzero),(proj2(Z.eqb_neq _ _)Nonmeta)in Run.
 destruct((U index=?U applyRecNone)||(U a=?U applyRecNone));[discriminate|].
 unfold applyRecChild;destruct(U tag=?1);[apply ignored_result;exact Run|].
 destruct((U b=?U applyRecNone)&&((U tag=?2)||((U tag=?4)||(U tag=?5))));[discriminate|].
 destruct(U tag=?2);apply ignored_result;exact Run.
Qed.
End AguaLFrontApplyRecChild.
Print Assumptions AguaLFrontApplyRecChild.apply_rec_child.
