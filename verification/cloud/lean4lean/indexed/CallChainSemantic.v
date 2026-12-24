(** A local identity at b has type T = b → b. An arbitrary declaration
    at a → c may be applied any positive number of times and compared
    with that identity precisely when both a and c coincide with T. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import BottomWorld.
From Joint Require CallChainInfer CallChainRaw CallChain.

Section Signature.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variables (U:nat) (G:list Arrows.tree) (n:name) (a c b:Arrows.tree).
Let T:=arr b b.
Let g:=telescope G.
Let ctx:=valid wf U G.
Hypothesis op : VHasType E U g (VConst n []) (A (arr a c)).
Local Abbreviation x := (ReferenceWhnfTyped.chain n b).

Lemma base : VHasType E U g (x 0) (A T).
Proof.
  exact (VHasType_lam (formed wf U g b)
    (@VDF_bvar E U _ _ _ (VLookupZero (A b) g))).
Qed.

Lemma arrow d : VHasType E U g (x d) (A a) -> VHasType E U g (x (S d)) (A c).
Proof.
  intro arg. pose proof op as h. rewrite fork in h.
  pose proof (VHasType_app h arg) as app. now rewrite BottomWorld.fixed in app.
Qed.

Lemma argument d : VExprWF E U g (x (S d)) -> VHasType E U g (x d) (A a).
Proof.
  intros [Y ok]. cbn [ReferenceWhnfTyped.chain] in ok.
  destruct (VHasType_app_inv wf ctx ok) as [D [R [fn arg]]].
  pose proof (VIsDefEq_uniqU wf inj ctx op fn) as pi. rewrite fork in pi.
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx pi)) as [u dom].
  exact (VDF_defeqDF (VDF_symm dom) arg).
Qed.

Lemma first d : VExprWF E U g (x (S d)) -> BottomCompare.same a T=true.
Proof.
  induction d as [|d ih];intro h.
  - apply agrees. exact (proj1 (@rigid E wf inj U _ a T ctx)
      (VIsDefEq_uniqU wf inj ctx (argument h) base)).
  - apply ih. exact (ex_intro _ _ (argument h)).
Qed.

Theorem principal d Y :
  VHasType E U g (x (S d)) Y <->
  CallChainInfer.valid a c b d=true /\ VIsDefEqU E U g (A c) Y.
Proof.
  unfold CallChainInfer.valid. rewrite andb_true_iff.
  destruct d as [|d];split.
  - intro ty. pose proof (ex_intro (fun Y=>VHasType E U g (x 1) Y) Y ty) as h.
    split;[split;[exact (first h)|reflexivity]|].
    exact (VIsDefEq_uniqU wf inj ctx (arrow (argument h)) ty).
  - intros [[eq _] rel]. apply agrees in eq. apply BottomWorld.same in eq.
    apply (VDF_defeqDF (VIsDefEqU_of_l wf inj ctx rel (formed wf U g c))).
    apply arrow. rewrite eq. exact base.
  - intro ty. pose proof (ex_intro (fun Y=>VHasType E U g (x (S (S d))) Y) Y ty) as h.
    pose proof (argument h) as prev. split.
    + split;[exact (first h)|]. apply agrees.
      exact (proj1 (@rigid E wf inj U _ a c ctx)
        (VIsDefEq_uniqU wf inj ctx prev (arrow (argument (ex_intro _ _ prev))))).
    + exact (VIsDefEq_uniqU wf inj ctx (arrow prev) ty).
  - intros [[eq same] rel]. apply agrees in eq,same.
    apply BottomWorld.same in eq,same.
    apply (VDF_defeqDF (VIsDefEqU_of_l wf inj ctx rel (formed wf U g c))).
    apply arrow. clear rel. induction d as [|d step].
    + rewrite same. apply arrow. rewrite eq. exact base.
    + rewrite same. now apply arrow.
Qed.

Theorem equal d :
  VIsDefEqU E U g (x (S d)) (x 0) <->
  BottomCompare.same a T=true /\ BottomCompare.same c T=true.
Proof.
  split.
  - intro eq. pose proof (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq base)) as ty.
    apply principal in ty as [ok eqc]. unfold CallChainInfer.valid in ok.
    apply andb_true_iff in ok. split;[exact (proj1 ok)|].
    apply agrees. exact (proj1 (@rigid E wf inj U _ c T ctx) eqc).
  - intros [ea ec]. apply agrees in ea,ec. apply BottomWorld.same in ea,ec.
    exists (A T). apply (VDF_proofIrrel (formed wf U g T));[|exact base].
    induction d as [|d ih];rewrite <-ec;apply arrow;rewrite ea;[apply base|assumption].
Qed.
End Signature.

Print Assumptions base.
Print Assumptions arrow.
Print Assumptions argument.
Print Assumptions first.
Print Assumptions principal.
Print Assumptions equal.
