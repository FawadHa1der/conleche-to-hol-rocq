(** Admission for any reliable comparison route, including lazy
    delta at internal arguments and at the signature boundary. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker EagerPolicy Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import PureMoreTrace Generated CrossBase CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  BodyAdmission ConvertSweep RunHeadReflect RunHeadGate Expose ExposeTyping
  AutoGate AutoAdmit ZeroFuel LazyInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Predict.
Variable choose : test.
Hypothesis works : reliable choose.
Variables (budget k:nat).
Let fuel := S (S k).
Definition header ds ps ty :=
  view (maximal ds) fuel ds ps empty_context
    (calc choose budget k ds ps empty_context ty).
Definition body ds ps ty e :=
  scoped 0 e &&
  match calc choose budget k ds ps empty_context e with
  | Some t => meet budget ds ps t ty && choose NormalReduction fuel ds ps empty_context t ty
  | None => false
  end.

Definition ready ds s n ps ty e :=
  plain_name ds n && names_unique ps && scoped 0 ty &&
  match header ds ps ty with
  | Some (ESort u) =>
    match s with
    | assumption => true
    | theorem => match quick fuel u with Accept true => body ds ps ty e | _ => false end
    | _ => body ds ps ty e
    end
  | _ => false
  end.

Context {ds:environment} {tr:list VDecl} {A:VEnv} (formed:chunks ds) (state:certified ds tr A).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let rel := proj1 (proj2 (recover state)).

Lemma sorts ps ty u : header ds ps ty = Some (ESort u) ->
  sort_of (checker fuel ds ps) empty_context ty = Accept u /\
  (exists t, infer fuel ds ps empty_context ty = Accept t /\
             whnf fuel ds ps empty_context t = Accept (ESort u)) /\
  exists T, read ps 0 ty = Some T /\ VIsType A (length ps) [] T.
Proof.
  intro h. destruct (view_method h) as (t & synth & gate & run & method).
  destruct (@LazyInfer.typed choose works budget k ds ps tr A empty_context [] ty t
    formed state eq_refl I synth) as (ok & X & U & r & p & proof).
  split.
  - unfold sort_of. unfold infer in ok. fold fuel in ok. rewrite ok. cbn [Syntax.bind].
    now rewrite method.
  - split;[exists t;exact (conj ok run)|].
    assert (local : slots empty_context 0) by (intros i bad;inversion bad).
    destruct (public_sound formed state local (gate_passive (ps:=ps) gate) p run)
      as (_ & V & v & eq).
    cbn [read] in v. destruct (vlevel_of_level ps u) as [i|];[|discriminate].
    injection v as <-.
    destruct (@VIsDefEq_isType A _ [] _ _ _ wf I proof) as [j wt].
    exists X. split;[exact r|]. exists i.
    exact (VDF_defeqDF (proj2 (eq []) _ I wt) proof).
Qed.

Lemma checked s n ps ty e u :
  find_decl n ds = None -> header ds ps ty = Some (ESort u) -> body ds ps ty e = true ->
  scoped 0 e = true /\ check fuel ds ps empty_context e ty = Accept tt /\
  Extension ds tr (entry s n ps ty e :: ds).
Proof.
  intros free h b. destruct (sorts h) as (sort & _ & Y & y & valid).
  apply andb_true_iff in b as [sc b].
  destruct (calc _ _ _ _ _ _ _) as [t|] eqn:synth;[|discriminate].
  apply andb_true_iff in b as [sem run].
  destruct (@LazyInfer.typed choose works budget k ds ps tr A empty_context [] e t
    formed state eq_refl I synth) as (ok & X & T & r & p & proof).
  split;[exact sc|]. split.
  - unfold check. fold fuel in ok. rewrite sort,ok. cbn [Syntax.bind].
    unfold defeq. rewrite (read_supported p ds),(read_supported y ds).
    cbn [andb]. unfold checker. now rewrite (works run).
  - destruct valid as [j vh].
    destruct (@VIsDefEq_isType A _ [] _ _ _ wf I proof) as [i inferred].
    pose proof (@ConvertSweep.compare_sound ds tr A ps formed state budget 0 [] t ty
      T Y _ _ I p y inferred vh sem) as eq.
    pose proof (VDF_defeqDF eq proof) as has.
    set (v := semantic n (length ps) Y X).
    destruct (@entry_valid s A v wf has (proj1 (all_names rel n) free)) as [E [step sched]].
    exists (result_decl s v),E. split;[|apply constant_ok]. constructor.
    + exact (entry_scan s n r y (parsed state)).
    + exact (VEnvDeclsWF_decl step (history state)).
    + exact (scheduled_declaration wf (safe state) step sched).
Qed.

Lemma given n ps ty u : find_decl n ds = None ->
  header ds ps ty = Some (ESort u) ->
  Extension ds tr (entry assumption n ps ty ty :: ds).
Proof.
  intros free h. destruct (sorts h) as (_ & _ & T & r & [v proof]).
  set (c := Build_VConstant (length ps) T).
  assert (valid : VConstantWF A c).
  { split; [now exists v|].
    destruct (VIsDefEq_closedN (VEnvWF_closed wf) proof (I : VCtxClosed [])) as [cl _].
    exact cl. }
  assert (exists E, venv_add_const A n c = Some E) as [E add].
  { unfold venv_add_const. rewrite (proj1 (all_names rel n) free). eexists;reflexivity. }
  pose proof (@VDeclWF_axiom A E (Build_VConstVal c n) valid add) as step.
  exists (VDAxiom (Build_VConstVal c n)),E. split;[|apply constant_ok].
  constructor.
  - exact (entry_scan assumption n r r (parsed state)).
  - exact (VEnvDeclsWF_decl step (history state)).
  - exact (scheduled_declaration wf (safe state) step I).
Qed.

Theorem extends s n ps ty e :
  ready ds s n ps ty e = true ->
  admit fuel ds (submit s n ps ty e) = Accept (entry s n ps ty e :: ds) /\
  Extension ds tr (entry s n ps ty e :: ds).
Proof.
  unfold ready,plain_name. rewrite !andb_true_iff.
  intros [[[good unique] scope] h].
  destruct (find_decl n ds) eqn:f;[discriminate|].
  destruct (primitive_lookup n) eqn:p;[discriminate|].
  apply andb_true_iff in good as [a b]. apply negb_true_iff in a,b.
  destruct (header ds ps ty) as [[| | |u| | | | | | | |]|] eqn:g;try discriminate.
  destruct (sorts g) as (_ & [t [i w]] & _).
  assert (check_ty : check_header fuel ds n ps ty = Accept tt).
  { unfold check_header. rewrite f,unique,scope,i. cbn [negb Syntax.bind]. now rewrite w. }
  destruct s as [|hint| |];cbn [submit admit];unfold checked_constant;rewrite ?a,check_ty;cbn [Syntax.bind].
  - exact (conj eq_refl (given f g)).
  - destruct (checked (definition hint) f g h) as (r & q & z).
    split;[unfold classify_primitive;now rewrite r,q,p,b|exact z].
  - destruct (quick fuel u) as [[]| |] eqn:j;try discriminate.
    destruct (checked theorem f g h) as (r & q & z). split;[|exact z].
    unfold check_proposition. rewrite i. cbn [Syntax.bind]. rewrite w. cbn [Syntax.bind].
    rewrite ZeroFuel.exact,j,r,q. reflexivity.
  - destruct (checked opaque f g h) as (r & q & z). split;[now rewrite r,q|exact z].
Qed.
End Predict.

Section Subsumption.
Variables (r q:test) (b k:nat) (ds:environment) (ps:list name).
Hypothesis larger : includes r q.

Lemma body_more ty e :
  body r b k ds ps ty e = true -> body q b k ds ps ty e = true.
Proof.
  unfold body. rewrite !andb_true_iff. intros [scope h]. split;[exact scope|].
  destruct (calc r b k ds ps empty_context e) as [t|] eqn:x;[|discriminate].
  rewrite (LazyInfer.monotone larger x). apply andb_true_iff in h as [left right].
  apply andb_true_iff. exact (conj left (larger right)).
Qed.

Lemma header_more ty t :
  header r b k ds ps ty = Some t -> header q b k ds ps ty = Some t.
Proof.
  unfold header. intro h. destruct (view_method h) as (u & x & _).
  now rewrite (LazyInfer.monotone larger x),<-x.
Qed.

Lemma ready_more s n ty e :
  ready r b k ds s n ps ty e = true -> ready q b k ds s n ps ty e = true.
Proof.
  unfold ready. intros condition. apply andb_true_iff in condition as [names h]. apply andb_true_iff.
  split;[exact names|].
  destruct (header r b k ds ps ty) as [[| | |u| | | | | | | |]|] eqn:z;try discriminate.
  rewrite (header_more z).
  destruct s;try exact h;try exact (body_more h).
  destruct (quick _ _) as [[]| |];try discriminate. exact (body_more h).
Qed.
End Subsumption.

Print Assumptions sorts.
Print Assumptions checked.
Print Assumptions given.
Print Assumptions extends.
Print Assumptions body_more.
Print Assumptions header_more.
Print Assumptions ready_more.
