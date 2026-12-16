(** The trimming loop returns the first non-zero length, or zero if it
    exhausts the slice. Its guard prevents unsigned subtraction wrapping.
    No assumptions on the arithmetic input slices are needed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaCheckerSourceProgram AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLArenaSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolTrim.
Local Notation P := AguaCheckerSourceProgram.

Definition scan test :=
  While (Compare Ult (Const (W 0)) (Var 1))
    (Seq (Ite test (Return [Var 1]) Skip)
      (Assign 1 (Binary BSub (Var 1) (Const (W 1))))).
Definition last := Binary BSub (Binary BAdd (Var 0) (Var 1)) (Const (W 1)).
Definition nonzero :=
  Compare Ne (Ld64T 0 (Binary BShr last (Const (W 40)))
    (Binary BAnd last (Const (W 1099511627775)))) (Const (W 0)).

Lemma code : lookup P "nat_trim" = Some AguaCheckerSourceFn1122.
Proof. reflexivity. Qed.
Lemma layout : body AguaCheckerSourceFn1122 = Seq (scan nonzero) (Return [Const (W 0)]).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke W U sub.
Lemma loop test k s sig t :
  exec P k (scan test) s = Ok (sig,t) ->
  heap t = heap s /\ U (hd (W 0) (retVal sig)) <= U (locals s 1).
Proof.
  revert s sig t. induction k as [|k IH]; intros s sig t Run; [discriminate|].
  rewrite exec_unroll in Run.
  cbn [scan step evalC evalCmp evalArgs evalE evalBin bind] in Run.
  destruct (U (W 0) <? U (locals s 1)) eqn:Positive;
    cbn [step evalC evalCmp evalArgs evalE evalBin bind] in Run.
  - destruct (evalC test s) as [[|]|err] eqn:Test;
      cbn [step evalC evalCmp evalArgs evalE evalBin bind] in Run; [| |discriminate].
    + injection Run as Signal Same. subst sig t. split; [reflexivity|apply Z.le_refl].
    + destruct (IH (setLoc s 1 (sub (locals s 1) (W 1))) sig t Run) as [Heap Bound].
      split; [exact Heap|]. cbn [locals setLoc Nat.eqb] in Bound.
      apply Z.ltb_lt in Positive. rewrite zero_unsigned in Positive.
      rewrite sub_unsigned,one_unsigned,Z.mod_small in Bound;
        pose proof (U_range (locals s 1)); lia.
  - injection Run as Signal Same. subst sig t. split; [reflexivity|].
    cbn [retVal hd]. rewrite zero_unsigned. exact (proj1 (U_range _)).
Qed.

Theorem trim k p n s vs t :
  invoke P (exec P k) "nat_trim" [p;n] s = Ok (vs,t) ->
  t = s /\ U (hd (W 0) vs) <= U n.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (sig & final & Body & Values & Done).
  subst vs t. destruct k as [|k]; [discriminate|].
  rewrite layout,exec_unroll in Body. cbn [step] in Body.
  destruct (bind_ok Body) as [[out mid] [Scan Tail]].
  destruct (loop nonzero (Datatypes.S k) (State (heap s) (localsInit [p;n])) out mid Scan)
    as [Heap Bound].
  destruct out as [| |result]; cbn [step evalArgs evalE bind] in Tail;
    injection Tail as Signal Same; subst sig final.
  all: split; [rewrite Heap; destruct s; reflexivity|exact Bound].
Qed.
End AguaLPendingPoolTrim.
Print Assumptions AguaLPendingPoolTrim.trim.
