(** The constructor-index error retains its owning type, as the exact source
    diagnostic prints both the constructor and the inductive owner. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportDiagnosticFields.
Theorem index_error_keeps_owner L params names constructors owner n rest j c ci :
  ExportC.findLastCtor n names constructors=Some c ->
  ctorCidx c=Some ci -> ci<>j ->
  ExportC.orderTypeCtors L params names constructors owner(n::rest)j=
    inl(ExportC.Invalid(ExportC.ConstructorIndex n owner ci j)).
Proof.
  intros Find Index Different;cbn[ExportC.orderTypeCtors];rewrite Find,Index.
  assert(E:(ci=?j)=false)by(apply Nat.eqb_neq;assumption).
  rewrite E;reflexivity.
Qed.
Definition sampleCtor:=mkIndCtorRec(mkCVRec 0[]0)false 0 0(Some 2)None.
Definition sampleLookups:=ExportC.mkLk(fun n=>inr(NNum NAnon n))
  (fun _=>inr LZero)(fun _=>inr(ESort LZero)).
Example owner_is_retained_before_later_lookups :
  ExportC.orderTypeCtors sampleLookups 0[NNum NAnon 7][sampleCtor]
    (NNum NAnon 9)[NNum NAnon 7]0=
    inl(ExportC.Invalid(ExportC.ConstructorIndex(NNum NAnon 7)(NNum NAnon 9)2 0)).
Proof. vm_compute;reflexivity. Qed.
End ExportDiagnosticFields.
Print Assumptions ExportDiagnosticFields.index_error_keeps_owner.
