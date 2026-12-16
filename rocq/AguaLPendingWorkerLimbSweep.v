(** In each shift iteration the tested physical store bounds the
    next destination. Uniformly track both the zero-offset right sweep
    and the left sweep following the run of padding zeroes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLReadOnlyCalls
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingWorkerLimbLoop
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLReadOnlyCalls
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingWorkerLimbFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbSweep.
Local Notation P := AguaCheckerSourceProgram.

Definition extra (left : bool) s := if left then U (locals s 6) else 0.
Definition destination (left : bool) v :=
  if left then AguaLPendingWorkerLimbMac.write 11 6 8 v
  else AguaLPendingWorkerLimbLoop.place 11 8 v.
Definition block left a v b := Seq a (Seq (destination left v) (Seq b (inc 8))).
Definition stable := [12%nat;6%nat;8%nat].
Definition Clean left a v b :=
  compatible 11 stable a = true /\ readOnlyCallsb reader a = true /\
  compatible 11 stable (destination left v) = true /\
  compatible 11 stable b = true /\ readOnlyCallsb reader b = true.
Definition Safe base left s := Pointer base 11 s /\
  U (poolIndex base) + extra left s + U (locals s 8) < 1099511627776.

Local Opaque AguaCheckerSourceProgram exec invoke set64 W U add bound.
Lemma emit base left k v s sig t :
  poolTier base = W 1 -> Safe base left s ->
  step P (exec P k) (destination left v) s = Ok (sig,t) ->
  sig = Normal /\ PoolPrefixAgree (heap s) (heap t) base /\
  U (poolIndex base) + extra left s + U (locals s 8) < capacity (heap s).
Proof.
  intros Hot Ready Run. destruct left.
  - exact (AguaLPendingWorkerLimbMac.store_two base 11 6 8 v k s sig t Hot Ready Run).
  - destruct Ready as [[Tier [Index Small]] Fits].
    cbn [extra] in Fits |- *. rewrite Z.add_0_r in Fits |- *.
    cbn [destination AguaLPendingWorkerLimbLoop.place step evalE bind] in Run.
    rewrite Tier,Index in Run.
    destruct (evalE v s) as [value|err]; cbn [bind] in Run; [|discriminate].
    lazymatch type of Run with context [bound ?i ?xs] => destruct (bound i xs) eqn:Room end;
      [|discriminate].
    injection Run as Signal Last. subst sig t.
    exact (conj eq_refl (observed _ _ _ value Hot Fits Room)).
Qed.

Lemma same_position base left s t :
  Safe base left s -> Saved 11 stable s t -> Safe base left t.
Proof.
  intros [Ptr Fits] Frame. split; [exact (pass _ _ _ _ _ Frame (or_introl eq_refl) Ptr)|].
  destruct Frame as [Loc _]. unfold extra.
  rewrite (Loc 6%nat (or_intror (or_intror (or_introl eq_refl)))),
    (Loc 8%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))). exact Fits.
Qed.

Lemma increment base left k s sig t :
  Pointer base 11 s -> U (poolIndex base) + extra left s + U (locals s 8) < capacity (heap s) ->
  step P (exec P k) (inc 8) s = Ok (sig,t) ->
  sig = Normal /\ Safe base left t /\ heap t = heap s.
Proof.
  intros Ptr Room Run. cbn [inc step evalE bind] in Run.
  injection Run as Signal Last. subst sig t.
  split;[reflexivity|]. split;[split;[exact Ptr|]|reflexivity].
  change (U (poolIndex base) + extra left s + U (add (locals s 8) (W 1)) < 1099511627776).
  pose proof (pool_index_bound base). destruct Ptr as [_ [_ Small]].
  change (capacity (heap s) < 1099511627776) in Small.
  assert (E : 0 <= extra left s) by (unfold extra;destruct left;[exact (proj1 (U_range _))|lia]).
  rewrite next by lia. lia.
Qed.

Lemma one base left a v b k s sig t :
  poolTier base = W 1 -> Clean left a v b -> Safe base left s ->
  step P (exec P k) (block left a v b) s = Ok (sig,t) ->
  sig = Normal /\ Safe base left t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot (First & ReadA & Store & Last & ReadB) Start Run.
  unfold block in Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run) as (r & u & A & Rest).
  destruct (loop _ _ _ _ _ _ _ A First (proj1 (proj1 Start))) as [N Frame].
  pose proof (same_position _ _ _ _ Start Frame) as Here.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ (Rest N)) as (q & w & Cell & Tail).
  destruct (emit _ _ _ _ _ _ _ Hot Here Cell) as [Done [Agree Room]].
  destruct (loop _ _ _ _ _ _ _ Cell Store (proj1 (proj1 Here))) as [_ CellFrame].
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ (Tail Done)) as (o & x & B & End).
  destruct (loop _ _ _ _ _ _ _ B Last (high _ _ _ _ CellFrame (proj1 (proj1 Here)))) as [Out Final].
  pose proof (join _ _ _ _ _ CellFrame Final) as Held.
  pose proof (pass _ _ _ _ _ Held (or_introl eq_refl) (proj1 Here)) as Ptr.
  assert (Fits : U (poolIndex base) + extra left x + U (locals x 8) < capacity (heap x)).
  { destruct Held as (Loc & _ & Cap & _). unfold extra.
    rewrite (Loc 6%nat (or_intror (or_intror (or_introl eq_refl)))),
      (Loc 8%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))),Cap. exact Room. }
  destruct (increment _ _ _ _ _ _ Ptr Fits (End Out)) as [Signal [After Equal]].
  split;[exact Signal|]. split;[exact After|].
  rewrite Equal,(AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ ReadB B).
  rewrite (AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ ReadA A) in Agree. exact Agree.
Qed.

Lemma sweep base left a v b n k s sig t :
  poolTier base = W 1 -> Clean left a v b -> Safe base left s ->
  step P (exec P k) (cycle 8 n (block left a v b)) s = Ok (sig,t) ->
  sig = Normal /\ Pointer base 11 t /\
  U (poolIndex base) + extra left t + U (locals t n) < 1099511627776 /\
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Form Ready Run. rewrite <- exec_unroll in Run.
  destruct (scan base 8 n (block left a v b) (Safe base left)
    (fun k s sig t Start _ => one base left a v b k s sig t Hot Form Start)
    _ _ _ _ Ready Run) as (Signal & [End Size] & Guard & Agree).
  split;[exact Signal|]. split;[exact End|]. split; [lia|exact Agree].
Qed.
End AguaLPendingWorkerLimbSweep.
