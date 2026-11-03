(** False cannot pass the actual source declaration value checker over the
    constructed basis. This uses the fully discharged source recursion knot. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceValues SourceBasisEnvironment SourceBasisKnot.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCapstone.
Import BlockInstallation CoreReduction CoreKnot.
Module BE:=SourceBasisEnvironment.
Section Capstone.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Let m:=@BE.model V C M H.
Theorem no_false_value : forall fuel mode cv value,
  verifiedChecks mode=true ->cv_type cv=EConst falseName[] ->
  checkConstantVal(checkerOps(pureKnot mode fuel))BE.env cv=ret tt ->
  SourceValues.checkValue(checkerOps(pureKnot mode fuel))BE.env cv value=ret tt ->False.
Proof.
  intros fuel mode cv value hv ht hc hh.
  pose proof(@SourceValues.value_typed V ST BE.env m(pureKnot mode fuel)
    (fun phi=>@SourceBasisKnot.sound V C M H phi fuel mode hv)cv value hc hh
    (fun _=>0)(fun _=>empty))as[_ hm].
  rewrite ht in hm;change(interp(em_cval m)BE.env(fun _=>0)(fun _=>empty)value ∈ˢ empty)in hm.
  exact(not_mem_empty hm).
Qed.
Theorem no_false_theorem : forall fuel mode cv value out,
  verifiedChecks mode=true ->cv_type cv=EConst falseName[] ->
  (checkConstantVal(checkerOps(pureKnot mode fuel))BE.env cv ;;
    SourceValues.checkThmVal(checkerOps(pureKnot mode fuel))BE.env cv value)=ret out ->False.
Proof.
  intros fuel mode cv value out hv ht h;apply bind_ok in h as[[][hc h]].
  destruct(SourceValues.theorem_run(checkerOps(pureKnot mode fuel))BE.env cv value out h)as[hh _].
  exact(no_false_value fuel mode cv value hv ht hc hh).
Qed.
End Capstone.
End SourceBasisCapstone.
Print Assumptions SourceBasisCapstone.no_false_theorem.
