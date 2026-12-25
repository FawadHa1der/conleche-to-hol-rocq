(** When the source batch has already been realized from empty, the
    receiving side needs just a disjoint name domain. All its local
    typing obligations follow by monotonicity. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory Declarations.
From Joint Require Import PureMoreTransport PrefixMatchReplay PrefixMatchRead
  PrefixMatchBridge MotiveDeclHistory.
From Grove Require Import SelectorMore SelectorPublic SelectorLocal.
From Canopy Require Graft.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma square d A B E F : venv_ordered A E -> install A d=Some B ->
  install E d=Some F -> venv_ordered B F.
Proof.
  intros [const eqs]. unfold install.
  destruct (venv_add_const_vals A (constants d)) as [L|] eqn:l;[|discriminate].
  destruct (venv_add_const_vals E (constants d)) as [R|] eqn:r;[|discriminate].
  injection 1 as <-. injection 1 as <-.
  destruct (insert_effect l) as [lc le]. destruct (insert_effect r) as [rc re].
  constructor.
  - intros n c. rewrite !raw_constants.
    specialize (lc (Build_VConstVal c n)). specialize (rc (Build_VConstVal c n)).
    cbn [vcv_name vcv_const] in lc,rc. rewrite lc,rc. intuition auto.
  - intro df. rewrite !raw_equations_spec,le,re. intuition auto.
Qed.

Lemma transport E A d : venv_ordered A E -> obligation A d -> obligation E d.
Proof.
  intros ord. destruct d;cbn [obligation];try tauto.
  all: eapply VConstantWF_mono || eapply VDefValWF_mono;exact ord.
Qed.

Theorem extend ds A B E F : Forall recognized ds ->
  venv_ordered A E -> extends A ds B -> build E ds=Some F ->
  extends E ds F /\ venv_ordered B F.
Proof.
  intros kinds ord steps. induction steps as [|d M B ds prior ih typed eq] in F,kinds|-*.
  - injection 1 as <-. split;[constructor|exact ord].
  - inversion kinds as [|x xs ok rest];subst.
    cbn [build]. destruct (build E ds) as [N|] eqn:part;[|discriminate].
    intro enter. destruct (ih N rest eq_refl) as [prefix inc].
    pose proof (step typed) as old.
    pose proof (proj2 (row ok old) (conj typed eq)) as priorTy.
    destruct (proj1 (row ok enter) (transport inc priorTy)) as [ty fresh].
    exact (conj (more prefix ty fresh) (square inc old enter)).
Qed.

Theorem batch f rs out ts B E : check_declarations f [] rs=Accept out ->
  scan out=Some ts -> VEnvDeclsWF ts B ->
  (Graft.disjoint E out <->
   exists F,build E ts=Some F /\ extends E ts F /\ venv_ordered B F).
Proof.
  intros run p valid.
  destruct (Graft.fresh run) as (ds&shape&n&ws&nd&_).
  rewrite app_nil_r in shape. subst ds.
  destruct (SelectorPublic.public PrefixMatchBridge.start run p valid) as (_&_&_&extra&split&_&ext).
  rewrite app_nil_r in split. subst extra.
  rewrite (@Graft.rebuild E _ _ ws p nd). split;[|intros (F&ok&_);now exists F].
  intros [F ok]. exists F. split;[assumption|].
  refine (@extend ts venv_empty B E F (proj1 (decoded ws p)) _ ext ok).
  constructor;[intros key c h;discriminate|intros df h;contradiction].
Qed.

Print Assumptions square.
Print Assumptions transport.
Print Assumptions extend.
Print Assumptions batch.
