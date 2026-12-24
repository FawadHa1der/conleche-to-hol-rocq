(** A sufficient, executable test for admission from a certified
    prefix. In particular the theorem conclusion includes the public
    run itself. No supplied dependency filter or admission trace. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import PureMoreTrace Generated CrossBase CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  BodyAdmission ConvertAdmission RunHeadReflect RunHeadGate
  Expose ExposeTyping ExposeStream AutoGate AutoInfer ZeroFuel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition plain_name ds n :=
  match find_decl n ds, primitive_lookup n with
  | None,None => negb (name_mem n reserved_names) &&
    negb (name_mem n [core_nat_name;core_zero_name;core_succ_name;
                       core_bool_name;core_false_name;core_true_name])
  | _,_ => false
  end.

Definition header k ds ps ty :=
  view (maximal ds) (S (S k)) ds ps empty_context
    (synth k ds ps empty_context ty).

Definition body k ds ps ty e :=
  scoped 0 e &&
  match synth k ds ps empty_context e with
  | Some t => core_alpha_eq t ty
  | None => false
  end.

Definition eligible k ds s n ps ty e :=
  plain_name ds n && names_unique ps && scoped 0 ty &&
  match header k ds ps ty with
  | Some (ESort u) =>
    match s with
    | assumption => true
    | theorem => match quick (S (S k)) u with Accept true => body k ds ps ty e | _ => false end
    | _ => body k ds ps ty e
    end
  | _ => false
  end.

Section Prove.
Context {ds:environment} {tr:list VDecl} {A:VEnv} (formed:chunks ds) (state:certified ds tr A).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Variable k:nat.
Let fuel := S (S k).

Lemma sorts ps ty u : header k ds ps ty = Some (ESort u) ->
  sort_of (checker fuel ds ps) empty_context ty = Accept u /\
  (exists t, infer fuel ds ps empty_context ty = Accept t /\
             whnf fuel ds ps empty_context t = Accept (ESort u)) /\
  exists T, read ps 0 ty = Some T /\ VIsType A (length ps) [] T.
Proof.
  intro h. destruct (view_method h) as (t & calc & gate & run & method).
  destruct (@AutoInfer.typed k ds tr A ps empty_context [] ty t formed state eq_refl I calc)
    as (ok & X & U & r & p & proof).
  split.
  - unfold sort_of. unfold infer in ok. unfold fuel. rewrite ok. cbn [Syntax.bind].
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

Lemma value_checked ps ty e u :
  header k ds ps ty = Some (ESort u) -> body k ds ps ty e = true ->
  scoped 0 e = true /\ check fuel ds ps empty_context e ty = Accept tt.
Proof.
  intros h b. destruct (sorts h) as [sort _]. apply andb_true_iff in b as [sc b].
  destruct (synth _ _ _ _ _) as [t|] eqn:calc;[|discriminate].
  destruct (@AutoInfer.typed k ds tr A ps empty_context [] e t formed state eq_refl I calc)
    as (ok & X & T & r & p & proof).
  destruct (sorts h) as (_ & _ & Y & y & _).
  split;[exact sc|]. unfold check. fold fuel in ok. rewrite sort,ok. cbn [Syntax.bind].
  unfold fuel,defeq. rewrite (read_supported p ds),(read_supported y ds).
  cbn [andb]. now rewrite (defeq_alpha (S k) ds ps empty_context b).
Qed.

Lemma run s n ps ty e :
  eligible k ds s n ps ty e = true ->
  admit fuel ds (submit s n ps ty e) = Accept (entry s n ps ty e :: ds).
Proof.
  unfold eligible,plain_name. rewrite !andb_true_iff.
  intros [[[good unique] scope] h].
  destruct (find_decl n ds) eqn:f;[discriminate|].
  destruct (primitive_lookup n) eqn:p;[discriminate|].
  apply andb_true_iff in good as [a b]. apply negb_true_iff in a,b.
  destruct (header k ds ps ty) as [[| | |u| | | | | | | |]|] eqn:g;try discriminate.
  destruct (sorts g) as (_ & [t [i w]] & _).
  assert (check_ty : check_header fuel ds n ps ty = Accept tt).
  { unfold check_header. rewrite f,unique,scope,i. cbn [negb Syntax.bind]. now rewrite w. }
  destruct s;cbn [submit admit];unfold checked_constant;rewrite ?a,check_ty;cbn [Syntax.bind].
  - reflexivity.
  - destruct (value_checked g h) as [r q]. unfold classify_primitive. now rewrite r,q,p,b.
  - destruct (quick (S (S k)) u) as [[]| |] eqn:j;try discriminate.
    destruct (value_checked g h) as [r q]. unfold check_proposition.
    rewrite i. cbn [Syntax.bind]. rewrite w. cbn [Syntax.bind].
    unfold fuel in *. rewrite ZeroFuel.exact,j,r,q. reflexivity.
  - destruct (value_checked g h) as [r q]. now rewrite r,q.
Qed.

Lemma data_ok s n ps ty e :
  primitive_lookup n = None -> body k ds ps ty e = true ->
  admit fuel ds (submit s n ps ty e) = Accept (entry s n ps ty e :: ds) ->
  Extension ds tr (entry s n ps ty e :: ds).
Proof.
  intros np b ok. apply andb_true_iff in b as [_ b].
  destruct (synth _ _ _ _ _) as [t|] eqn:calc;[|discriminate].
  refine (proj2 (@ExposeStream.value_step (maximal ds) 0 fuel ds tr A s n ps ty e
    (entry s n ps ty e :: ds) _ formed state _ ok)).
  unfold value. rewrite np. change (Nat.pred fuel) with (S k).
  rewrite (to_meet calc). unfold fit. unfold core_alpha_eq in b.
  destruct (core_alpha 256 t ty) as [[] rem] eqn:q;[|discriminate].
  now rewrite (@core_alpha_sound t 256 ty rem q).
Qed.

Lemma axiom_ok n ps ty u : find_decl n ds = None ->
  header k ds ps ty = Some (ESort u) ->
  Extension ds tr (entry assumption n ps ty ty :: ds).
Proof.
  intros free h. destruct (sorts h) as (_ & _ & T & r & [v proof]).
  set (c := Build_VConstant (length ps) T).
  assert (valid : VConstantWF A c).
  { split; [now exists v|].
    destruct (VIsDefEq_closedN (VEnvWF_closed wf) proof (I : VCtxClosed [])) as [cl _].
    exact cl. }
  pose proof (proj1 (proj2 (recover state))) as rel.
  assert (exists E, venv_add_const A n c = Some E) as [E add].
  { unfold venv_add_const. rewrite (proj1 (all_names rel n) free). eexists;reflexivity. }
  pose proof (@VDeclWF_axiom A E (Build_VConstVal c n) valid add) as step.
  exists (VDAxiom (Build_VConstVal c n)),E. split;[|apply constant_ok].
  constructor.
  - exact (entry_scan assumption n r r (parsed state)).
  - exact (VEnvDeclsWF_decl step (history state)).
  - exact (scheduled_declaration wf (safe state) step I).
Qed.

Theorem extends s n ps ty e : eligible k ds s n ps ty e = true ->
  admit fuel ds (submit s n ps ty e) = Accept (entry s n ps ty e :: ds) /\
  Extension ds tr (entry s n ps ty e :: ds).
Proof.
  intro h. pose proof (run h) as ok. split;[exact ok|].
  unfold eligible,plain_name in h. rewrite !andb_true_iff in h.
  destruct h as [[[good _] _] h].
  destruct (find_decl n ds) eqn:f;[discriminate|].
  destruct (primitive_lookup n) eqn:p;[discriminate|].
  destruct (header k ds ps ty) as [[| | |u| | | | | | | |]|] eqn:g;try discriminate.
  destruct s.
  - exact (axiom_ok f g).
  - exact (data_ok p h ok).
  - destruct (quick (S (S k)) u) as [[]| |]; try discriminate. exact (data_ok p h ok).
  - exact (data_ok p h ok).
Qed.
End Prove.

Print Assumptions sorts.
Print Assumptions value_checked.
Print Assumptions run.
Print Assumptions data_ok.
Print Assumptions axiom_ok.
Print Assumptions extends.
