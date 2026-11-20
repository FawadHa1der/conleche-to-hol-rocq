(** A successful actual apply_rec invocation discharges every numeric NONE
    guard before any selected arena helper can run. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecAccepted.
Theorem apply_rec_accepted_numeric p fuel name strName numName levelName s tag index a b c values final:
 lookup p name=Some(exactApplyRec strName numName levelName)->
 U tag<>0->U tag<>7->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(values,final)->
 index<>applyRecNone /\ a<>applyRecNone /\
 ((U tag=2 \/ U tag=4 \/ U tag=5)->b<>applyRecNone).
Proof.
 intros Lookup Nonzero Nonmeta Run;split.
 - intro Bad;pose proof(apply_rec_long_invoke p fuel name strName numName levelName s tag index a b c Lookup Nonzero Nonmeta(or_introl Bad))as Reject.
   rewrite Reject in Run;discriminate.
 - split.
   + intro Bad;pose proof(apply_rec_long_invoke p fuel name strName numName levelName s tag index a b c Lookup Nonzero Nonmeta(or_intror Bad))as Reject.
     rewrite Reject in Run;discriminate.
   + intros Kind Bad;pose proof(apply_rec_long_c_invoke p fuel name strName numName levelName s tag index a b c Lookup Kind Bad)as Reject.
     rewrite Reject in Run;discriminate.
Qed.
End AguaLFrontApplyRecAccepted.
Print Assumptions AguaLFrontApplyRecAccepted.apply_rec_accepted_numeric.
