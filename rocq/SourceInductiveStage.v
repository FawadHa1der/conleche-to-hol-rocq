(** Exact inductive/quotient branches of Kernel/CheckDecl.lean, including
    the order of basis recognition, parameter validation and shape dispatch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax SyntaxEquality Denotes Semantics
  BlockParts BlockInstall BlockTail BasisSyntax SourceCanon SourcePins SourceBasisStage SourcePartialInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInductiveStage.
Import BlockInstallation.
Module B:=InductiveBlocks.
Fixpoint shapelessFormers ops env block : Result unit:=match block with
  | []=>ret tt|ci::rest=>(match ci with CIInd cv _=>checkConstantVal ops env cv|_=>ret tt end);;
      shapelessFormers ops env rest end.
Definition shapeless ops env block : Result Env:=shapelessFormers ops env block;;fail Unsupported FormerTelescope.
Definition inductive ops env block np : Result Env:=match SourcePins.basisPinHit block with
  | Some kind=>SourceBasisStage.check env kind
  | None=>guard(SourcePins.indParamsOk np block)Invalid ParameterMismatch;;
      match B.blockParts np block with
      | Some p=>UniformBlockInstall.checkBlock ops env block(B.toBlockShape p)
      | None=>shapeless ops env block end end.
Definition quotient env k cv : Result Env:=if SourcePins.quotPinHit k cv then
  match k with QType=>SourceBasisStage.check env BasisQuot|_=>ret env end
  else fail Unsupported FormerTelescope.
Definition quotientSound env cv : Result Env:=
  if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw then ret env
  else fail Unsupported FormerTelescope.
Theorem shapeless_never : forall ops env block out,shapeless ops env block<>ret out.
Proof.
  intros ops env block out h;unfold shapeless in h;apply bind_ok in h as[[][hp h]];discriminate.
Qed.
Theorem inductive_run : forall ops env block np out,inductive ops env block np=ret out ->
  (exists kind,SourcePins.basisPinHit block=Some kind /\SourceBasisStage.check env kind=ret out) \/
  (SourcePins.basisPinHit block=None /\SourcePins.indParamsOk np block=true /\
    exists p,B.blockParts np block=Some p /\UniformBlockInstall.checkBlock ops env block(B.toBlockShape p)=ret out).
Proof.
  intros ops env block np out h;unfold inductive in h;destruct(SourcePins.basisPinHit block)as[kind|]eqn:hk.
  - left;exists kind;auto.
  - right;apply bind_ok in h as[[][hg h]];apply guard_ok in hg as[hg _];split;[reflexivity|split;[exact hg|]].
    destruct(B.blockParts np block)as[p|]eqn:hp.
    + exists p;auto.
    + exfalso;exact(shapeless_never ops env block out h).
Qed.
Theorem quotient_run : forall env k cv out,quotient env k cv=ret out ->
  SourcePins.quotPinHit k cv=true /\
  ((k=QType /\SourceBasisStage.check env BasisQuot=ret out) \/(k<>QType /\out=env)).
Proof.
  intros env k cv out h;unfold quotient in h;destruct(SourcePins.quotPinHit k cv)eqn:hp;[|discriminate].
  split;[reflexivity|];destruct k;[left;auto|right;inversion h;split;congruence..].
Qed.
Section Models.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition pinned_inductive_model : forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m ->
  forall ops block np kind out,SourcePins.basisPinHit block=Some kind ->inductive ops env block np=ret out ->
  {outModel:EnvModel out & SourcePartialInvariant.Holds C M H out outModel}.
Proof.
  intros env m hm ops block np kind out hk hr;unfold inductive in hr;rewrite hk in hr.
  exact(SourcePartialInvariant.basis C M H env m hm kind out hr).
Defined.
Definition quotient_model : forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m ->
  forall k cv out,quotient env k cv=ret out ->
  {outModel:EnvModel out & SourcePartialInvariant.Holds C M H out outModel}.
Proof.
  intros env m hm k cv out hr;unfold quotient in hr.
  destruct(SourcePins.quotPinHit k cv);[|discriminate];destruct k.
  - exact(SourcePartialInvariant.basis C M H env m hm BasisQuot out hr).
  - inversion hr;subst out;exists m;exact hm.
  - inversion hr;subst out;exists m;exact hm.
  - inversion hr;subst out;exists m;exact hm.
  - inversion hr;subst out;exists m;exact hm.
Defined.
End Models.
End SourceInductiveStage.
Print Assumptions SourceInductiveStage.inductive_run.
Print Assumptions SourceInductiveStage.pinned_inductive_model.
Print Assumptions SourceInductiveStage.quotient_model.
