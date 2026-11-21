(** Original size dispatch is total, pure and exact for every word kind. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveSizeCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveSizeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveSizeExecution.
Local Opaque U W eqb.
Theorem ind_size_step p k s:step p k indSizeBody s=Ok(Returned[indSizeValue(locals s 0)],s).
Proof.
 unfold indSizeBody,indSizeValue;cbn[step evalC evalE evalCmp evalArgs bind].
 destruct(eqb(locals s 0)(W 0));cbn[bind orb];[reflexivity|].
 destruct(eqb(locals s 0)(W 2));cbn[bind];[reflexivity|].
 destruct(eqb(locals s 0)(W 1));cbn[bind];[reflexivity|].
 destruct(eqb(locals s 0)(W 3));reflexivity.
Qed.
Theorem ind_size_invoke p fuel name s kind:
 lookup p name=Some exactIndSize->
 invoke p(exec p(Datatypes.S fuel))name[kind]s=Ok([indSizeValue kind],s).
Proof.
 intro Lookup;unfold invoke;rewrite Lookup;cbn[exactIndSize body exec];rewrite ind_size_step.
 cbn[locals localsInit nth bind retVal heap];destruct s;reflexivity.
Qed.
End AguaLFrontInductiveSizeExecution.
Print Assumptions AguaLFrontInductiveSizeExecution.ind_size_invoke.
