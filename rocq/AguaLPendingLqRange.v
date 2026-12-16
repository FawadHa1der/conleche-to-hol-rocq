(** Check all exits of the level comparison family, including the
    reverse comparison and every helper on the mutual recursion cycle.
    Only immediate returns of constants and results of single-output
    calls in the family are admitted. The analysis forgets a result
    after any intervening statement and never assumes readable inputs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLStage
  AguaLEnvPromoteCv AguaLPendingValueCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLStage
  AguaLEnvPromoteCv AguaLPendingValueCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqRange.

Definition Three x := x = W 0 \/ x = W 1 \/ x = W 2.
Definition answers name := existsb (String.eqb name)
  ["lvl_eq";"lv_equiv";"lv_leq";"lv_rest";"lv_imax";"lv_imax_l";
   "lv_imax_r";"lv_cases";"lv_cases_at"].
Definition mark c :=
  match c with
  | Call [x] name _ => if answers name then Some x else None
  | _ => None
  end.
Definition Known (i : option nat) s :=
  match i with Some x => Three (locals s x) | None => True end.
Definition allowed (i : option nat) e :=
  match e with
  | Const x => X64Words.eqb x (W 0) ||
      X64Words.eqb x (W 1) || X64Words.eqb x (W 2)
  | Var x => match i with Some y => Nat.eqb x y | None => false end
  | _ => false
  end.
Fixpoint accepts (i : option nat) (c : stmt) {struct c} : bool :=
  match c with
  | Skip | St64 _ _ _ | Call _ _ _ => true
  | Return [e] => allowed i e
  | Seq a b => accepts i a && accepts (mark a) b
  | Ite _ a b => accepts i a && accepts i b
  | _ => false
  end.
Definition check (p : program) :=
  forallb (fun e => negb (answers (fst e)) || accepts None (body (snd e))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd, answers name = true -> lookup p name = Some fd ->
  accepts None (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Local Opaque W U add mul X64Words.eqb AguaCheckerSourceProgram.

Lemma returned i s es values :
  Known i s -> accepts i (Return es) = true -> evalArgs es s = Ok values ->
  Three (head_word values).
Proof.
  destruct es as [|e [|other rest]]; intros Before Good Run; try discriminate Good.
  destruct e as [x|x|b a d|a j|a j|a|a|test a d|table j|g|a tier j|a tier|source j|a tier j|a tier j high]; try discriminate Good;
    cbn [evalArgs evalE bind] in Run; injection Run as Result; subst values.
  - cbn [accepts allowed] in Good. unfold Three. cbn [head_word hd].
    rewrite !orb_true_iff, !X64Words.eqb_spec in Good. tauto.
  - destruct i as [j|]; [|discriminate Good].
    cbn [accepts allowed] in Good. apply Nat.eqb_eq in Good. subst j. exact Before.
Qed.

Definition Calls p k := forall name args s values t,
  answers name = true -> invoke p k name args s = Ok (values,t) ->
  Three (head_word values).

Lemma sound p k :
  Calls p k ->
  forall c i s sig t, Known i s -> accepts i c = true ->
    step p k c s = Ok (sig,t) ->
    Three (head_word (retVal sig)) /\ (sig = Normal -> Known (mark c) t).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros i s sig t Before Good Run; cbn [accepts] in Good; try discriminate Good;
    cbn [step] in Run.
  - injection Run as Signal Last. subst sig. split; [left; reflexivity|intros; exact I].
  - destruct (bind_ok Run) as [index [_ Rest]].
    destruct (bind_ok Rest) as [value [_ Result]].
    destruct (bound index (words (heap s) (tier0 a))); [|discriminate].
    injection Result as Signal Last. subst sig.
    split; [left; reflexivity|intros; exact I].
  - apply andb_true_iff in Good as [A B].
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    destruct (IHc i s flag mid Before A First) as [Result Keep].
    split; [|intros; exact I]. destruct flag.
    + exact (proj1 (IHd (mark c) mid sig t (Keep eq_refl) B Rest)).
    + injection Rest as Signal Last. subst sig. exact Result.
    + injection Rest as Signal Last. subst sig. exact Result.
  - apply andb_true_iff in Good as [A B].
    destruct (bind_ok Run) as [test [_ Branch]].
    split; [|intros; exact I]. destruct test.
    + exact (proj1 (IHc i s sig t Before A Branch)).
    + exact (proj1 (IHd i s sig t Before B Branch)).
  - destruct (bind_ok Run) as [values [Args Result]].
    injection Result as Signal Last. subst sig.
    split; [exact (returned i s es values Before Good Args)|discriminate].
  - destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    injection Result as Signal Last. subst sig t.
    split; [left; reflexivity|]. intros _.
    destruct xs as [|x [|y ys]]; [exact I| |exact I].
    cbn [mark]. destruct (answers f) eqn:Selected; [|exact I].
    change (Three (if Nat.eqb x x then hd (W 0) rs else locals mid x)).
    rewrite Nat.eqb_refl.
    exact (IH f vs s rs mid Selected Call).
Qed.

Theorem family p fuel : check p = true -> Calls p (exec p fuel).
Proof.
  intro Safe. induction fuel as [|fuel IH]; intros name args s values t Yes Call;
    unfold invoke in Call; destruct (lookup p name) as [fd|] eqn:Find;
    try discriminate Call.
  destruct (bind_ok Call) as [[sig mid] [Run Result]].
  injection Result as Replies Last. subst values.
  rewrite exec_unroll in Run.
  exact (proj1 (sound p (exec p fuel) IH (body fd) None _ _ _ I
    (closed p Safe name fd Yes Find) Run)).
Qed.

Theorem level fuel m x y replies t :
  run AguaCheckerSourceProgram fuel "lvl_eq" [x;y] m = Ok (replies,t) ->
  Three (head_word replies).
Proof.
  intro Call. exact (family AguaCheckerSourceProgram fuel checked "lvl_eq" [x;y]
    _ _ _ eq_refl (from_run _ _ _ _ _ _ Call)).
Qed.
End AguaLPendingLqRange.
Print Assumptions
  AguaLPendingLqRange.checked
  AguaLPendingLqRange.sound
  AguaLPendingLqRange.family
  AguaLPendingLqRange.level.
