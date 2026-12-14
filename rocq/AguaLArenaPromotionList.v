(** The three EREC walks in ConAgua/Arena/Promote.lean, lines 408–442.
    The model unrolls the list recursion in PromoteRec.listW. Each element
    still runs the real promoter on the current heap. A store targets the
    heap returned by that call, and the next read sees the stored value if
    the two ranges overlap. Both failures and successful returns are kept. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPromotionList.

Inductive promotionKind := Names | Levels | Expressions.
Definition elementName kind := match kind with
  | Names => "promote_n" | Levels => "promote_l" | Expressions => "promote_e"
  end.
Definition listName kind := match kind with
  | Names => "promote_n_list" | Levels => "promote_l_list" | Expressions => "promote_e_list"
  end.
Definition listDecl kind := match kind with
  | Names => AguaCheckerSourceFn1348
  | Levels => AguaCheckerSourceFn1344
  | Expressions => AguaCheckerSourceFn1341
  end.

Definition listBody kind :=
  Seq (Ite (Compare Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
  (Seq (Assign 4 (Ld64 136 (Var 1)))
  (Seq (Call [5%nat] (elementName kind) [Var 0; Var 4])
  (Seq (St64 136 (Var 3) (Var 5))
  (Seq (Call [6%nat] (listName kind)
    [Var 0; Binary BAdd (Var 1) (Const (W 1)); Binary BSub (Var 2) (Const (W 1));
     Binary BAdd (Var 3) (Const (W 1))])
    (Return [Const (W 0)]))))).

Lemma list_literal kind : listDecl kind = FunDecl 4 7 (listBody kind).
Proof. destruct kind; reflexivity. Qed.

(** The caller's locals are invisible to the callee, including on error. *)
Lemma invoke_from_run p fuel name args s :
  invoke p (exec p fuel) name args s =
  match run p fuel name args (heap s) with
  | Ok (values, m) => Ok (values, State m (locals s))
  | Error e => Error e
  end.
Proof.
  unfold run, invoke; destruct (lookup p name) as [fd|]; [|reflexivity].
  cbn [heap].
  destruct (exec p fuel (body fd) (State (heap s) (localsInit args)))
    as [[signal after]|error]; reflexivity.
Qed.

(** [f] is the source argument for each element. Only the interpreter
    budget decreases across the list. The empty path consumes one step. *)
Fixpoint promoteList p kind fuel m f o len q : result mem :=
  match fuel with
  | O => Error OutOfFuel
  | Datatypes.S k =>
    if X64Words.eqb len (W 0) then Ok m else
    bind (ld64 m (tier0 136) o) (fun x =>
    bind (run p k (elementName kind) [f; x] m) (fun out =>
      let '(values, after) := out in
      if bound q (words after (tier0 136)) then
        promoteList p kind k (set64 after (tier0 136) q (hd (W 0) values))
          f (add o (W 1)) (sub len (W 1)) (add q (W 1))
      else Error OutOfBounds))
  end.

Local Opaque run U W add sub ld64 bound set64.

Theorem promote_list_execution p kind fuel s f o len q :
  lookup p (listName kind) = Some (listDecl kind) ->
  invoke p (exec p fuel) (listName kind) [f; o; len; q] s =
  match promoteList p kind fuel (heap s) f o len q with
  | Ok m => Ok ([W 0], State m (locals s))
  | Error e => Error e
  end.
Proof.
  intro Code; revert s o len q.
  induction fuel as [|fuel IH]; intros s o len q;
    unfold invoke at 1; rewrite Code, list_literal; [reflexivity|].
  cbn [exec body listBody step evalC evalE evalCmp bind locals localsInit nth heap promoteList].
  destruct (X64Words.eqb len (W 0));
    cbn [step evalArgs evalE bind locals localsInit nth heap retVal]; [reflexivity|].
  destruct (ld64 (heap s) (tier0 136) o) as [x|error];
    cbn [step evalArgs evalE bind locals localsInit nth heap setLoc Nat.eqb]; [|reflexivity].
  rewrite invoke_from_run; cbn [heap setLoc].
  destruct (run p fuel (elementName kind) [f; x] (heap s)) as [[values after]|error];
    cbn [bind step evalE heap locals setLocs setLoc localsInit nth Nat.eqb]; [|reflexivity].
  destruct (bound q (words after (tier0 136)));
    cbn [bind step evalArgs evalE evalBin heap locals setLocs setLoc setHeap localsInit nth Nat.eqb];
    [|reflexivity].
  rewrite IH; cbn [heap setHeap].
  destruct (promoteList p kind fuel (set64 after (tier0 136) q (hd (W 0) values))
    f (add o (W 1)) (sub len (W 1)) (add q (W 1))); reflexivity.
Qed.

Lemma promote_list_fuel p kind fuel m f o len q final :
  promoteList p kind fuel m f o len q = Ok final -> U len < Z.of_nat fuel.
Proof.
  revert m o len q; induction fuel as [|fuel IH]; intros m o len q Run; [discriminate|].
  cbn [promoteList] in Run; destruct (X64Words.eqb len (W 0)) eqn:Empty.
  - apply X64Words.eqb_spec in Empty; rewrite Empty, zero_unsigned; lia.
  - destruct (ld64 m (tier0 136) o) as [x|error]; cbn [bind] in Run; [|discriminate].
    destruct (run p fuel (elementName kind) [f; x] m) as [[values after]|error];
      cbn [bind] in Run; [|discriminate].
    destruct (bound q (words after (tier0 136))); [|discriminate].
    pose proof (IH _ _ _ _ Run) as Tail.
    unfold X64Words.eqb in Empty; rewrite zero_unsigned in Empty; apply Z.eqb_neq in Empty.
    pose proof (U_range len).
    rewrite sub_unsigned, one_unsigned, Z.mod_small in Tail; lia.
Qed.

Theorem promote_list_success p kind fuel s f o len q values final :
  lookup p (listName kind) = Some (listDecl kind) ->
  invoke p (exec p fuel) (listName kind) [f; o; len; q] s = Ok (values, final) ->
  values = [W 0] /\ locals final = locals s /\ U len < Z.of_nat fuel /\
  promoteList p kind fuel (heap s) f o len q = Ok (heap final).
Proof.
  intros Code Run; rewrite (promote_list_execution p kind fuel s f o len q Code) in Run.
  destruct (promoteList p kind fuel (heap s) f o len q) as [m|error] eqn:Model;
    [|discriminate].
  injection Run as Values Final; subst values final.
  split; [reflexivity|split; [reflexivity|split; [|reflexivity]]].
  exact (promote_list_fuel p kind fuel (heap s) f o len q m Model).
Qed.

End AguaLArenaPromotionList.
Print Assumptions AguaLArenaPromotionList.list_literal.
Print Assumptions AguaLArenaPromotionList.promote_list_execution.
Print Assumptions AguaLArenaPromotionList.promote_list_success.
