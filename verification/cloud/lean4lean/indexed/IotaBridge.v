(** The executable's open call, branch context, reduction result and
    inferred type all map to the same declarative equality. No erasure
    of parameters or replacement of the constructor's index is used. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel Checker DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import PureMoreTransport StratChain BlockWeakening
  IndexedDecl IndexedHistory IndexedDelta SingletonStep SingletonBridge
  Singleton Prefix ExecutableIota CallReader.
From Joint Require HiddenDecl HiddenCollapse.
Import ListNotations OpenRule.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma restrict_block A F d E :
  venv_ordered F A -> venv_add_induct A d = Some E ->
  exists Q, venv_add_induct F d = Some Q /\ venv_ordered Q E.
Proof.
  intro ord. unfold venv_add_induct.
  destruct (venv_add_const_vals A (ind_type_consts d)) as [M|] eqn:a; [|discriminate].
  destruct (venv_add_const_vals M (ind_ctor_consts d)) as [N|] eqn:b; [|discriminate].
  destruct (venv_add_const_vals N (vid_recs d)) as [P|] eqn:c; [|discriminate].
  injection 1 as <-.
  destruct (restrict_insert ord a) as [X [x m]].
  destruct (restrict_insert m b) as [Y [y n]].
  destruct (restrict_insert n c) as [Z [z p]].
  rewrite x,y,z. eexists. split; [reflexivity|]. constructor.
  - intros nm ci. rewrite !raw_constants. exact (venv_ord_const p).
  - intro df. rewrite !raw_equations_spec. intros [q|q].
    + now left.
    + right. exact (venv_ord_defeq p q).
Qed.

Lemma indexed_open w U v F :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some F ->
  VCtxWF F U (ctx w v) /\
  VIsDefEq F U (ctx w v) (IndexedDecl.call w U) IndexedDecl.branch (result w 2).
Proof.
  intros wv add.
  destruct (signature add) as [h k].
  pose proof (VEnvDeclsWF_to_VEnvWF (history wv add)) as wf.
  split.
  - exact (strat_cons (strat_cons (@strat_cons F U [] _ _ I (tm h wv []))
      (@tminor F w U v h)) (VHasType_sort F U _ VLZero I)).
  - exact (proj1 (iota_at_field h wv k (VEnvWF_closed wf))
      (@VIsDefEq_extra0 _ (rule w U v) wf
        (addInduct_iotas add (or_introl eq_refl)))).
Qed.

Definition agreement s E :=
  let ps := params s in
  exists G x y T,
    context ps (bound_context (locals s)) = Some G /\
    read ps (length G) (redex s) = Some x /\ read ps (length G) reduct = Some y /\
    read ps (length G) (OpenRule.output s) = Some T /\
    VCtxWF E (length ps) G /\ VIsDefEq E (length ps) G x y T.

Lemma open_agreement s E :
  venv_add_induct venv_empty (SingletonStep.output s) = Some E -> agreement s E.
Proof.
  intro add. destruct s.
  - destruct (HiddenDecl.signature add) as [h _].
    exists (HiddenDecl.ctx VLZero), (HiddenDecl.call 0), HiddenDecl.result, (HiddenDecl.fiber 2).
    do 4 (split; [reflexivity|]). split.
    + exact (strat_cons (strat_cons (@strat_cons E 0 [] _ _ I (@HiddenDecl.tm E 0 VLZero h I []))
        (@HiddenDecl.tminor E 0 VLZero h)) (VHasType_sort E 0 _ VLZero I)).
    + exact (@HiddenCollapse.iota E 0 VLZero I add).
  - exists (ctx false (VLParam 0)), (IndexedDecl.call false 1), IndexedDecl.branch, (result false 2).
    do 4 (split; [reflexivity|]). exact (@indexed_open false 1 (VLParam 0) E (le_n 1) add).
  - exists (ctx true VLZero), (IndexedDecl.call true 0), IndexedDecl.branch, (result true 2).
    do 4 (split; [reflexivity|]). exact (@indexed_open true 0 VLZero E I add).
Qed.

Theorem prefixed_agreement A E s :
  venv_add_induct A (SingletonStep.output s) = Some E -> agreement s E.
Proof.
  intro add. assert (ord : venv_ordered venv_empty A) by
    (split; cbn; intros; [discriminate|contradiction]).
  destruct (restrict_block ord add) as [Q [a sub]].
  destruct (open_agreement a) as (G & x & y & T & g & u & v & t & wg & eq).
  exists G,x,y,T. split; [exact g|]. split; [exact u|]. split; [exact v|]. split; [exact t|].
  split; [|exact (VEnvOrdered_preserve_VIsDefEq sub eq)].
  refine (@theory_context Q E _ _ _ wg). intros W H e f X h.
  exact (VEnvOrdered_preserve_VIsDefEq sub h).
Qed.

Lemma open_run env n s :
  let ds := block s ++ env in
  whnf (4+n) ds (params s) (locals s) (redex s) = Accept reduct /\
  infer (2+n) ds (params s) (locals s) (redex s) = Accept (OpenRule.output s) /\
  infer (2+n) ds (params s) (locals s) reduct = Accept (OpenRule.output s) /\
  check_defeq (5+n) ds (params s) (locals s) (redex s) reduct = Accept tt.
Proof. destruct s; repeat split; reflexivity. Qed.

Theorem admitted_open fuel env A trace s recs ds :
  VEnvDeclsWF trace A -> DefEqInjectivity A -> same_names env A ->
  admit_inductive fuel env [family s] [constructor_at s] recs = Accept ds ->
  exists E,
    project_block (firstn 3 ds) = Some (SingletonStep.output s) /\
    VEnvDeclsWF (VDInduct (SingletonStep.output s) :: trace) E /\
    sound E /\ agreement s E /\
    forall n,
      whnf (4+n) ds (params s) (locals s) (redex s) = Accept reduct /\
      infer (2+n) ds (params s) (locals s) (redex s) = Accept (OpenRule.output s) /\
      infer (2+n) ds (params s) (locals s) reduct = Accept (OpenRule.output s) /\
      check_defeq (5+n) ds (params s) (locals s) (redex s) reduct = Accept tt.
Proof.
  intros hist inj names ok.
  destruct (bridge hist inj names ok) as (E & -> & proj & add & next & _ & _ & _ & good).
  exists E. split; [exact proj|]. split; [exact next|]. split; [exact good|].
  split; [exact (prefixed_agreement add)|]. intro n. exact (open_run env n s).
Qed.

Print Assumptions restrict_block.
Print Assumptions indexed_open.
Print Assumptions open_agreement.
Print Assumptions prefixed_agreement.
Print Assumptions open_run.
Print Assumptions admitted_open.
