(** The service can choose any positive prefix that fits the current
    request. Induct on the unread length so growth and short reads
    need no predetermined schedule. EOF is requested after the last
    exact fill, even when that fill forced a final realloc. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64PrintGuard X64ELFMapping X64OutputSteps X64MainCloseDecode X64MainClose X64MainReadRequest
  X64MainReadEntry X64MainReadNop X64MainReadBytes X64MainReadStep X64MainReadLoop
  X64MainGrowCall X64MainGrowNext AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64PrintGuard X64ELFMapping X64OutputSteps X64MainCloseDecode X64MainClose X64MainReadRequest
  X64MainReadEntry X64MainReadNop X64MainReadBytes X64MainReadStep X64MainReadLoop
  X64MainGrowCall X64MainGrowNext AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowLoop.

Definition Feeds (act : ReadService) f b sp jobs desc input :=
  forall cap ptr xs pending sent, input = xs ++ pending -> pending <> [] ->
    Cursor f b sp jobs desc cap ptr xs sent ->
    regs sent RSI = offset ptr (List.length xs) ->
    U (regs sent RDX) = U cap - amount xs ->
    exists ys tail stop p, pending = ys ++ tail /\ Nonempty ys /\
      amount ys <= U (regs sent RDX) /\ Delivered act b sp ptr xs ys sent stop p.

Definition Eof (act : ReadService) f b sp jobs desc input :=
  forall cap ptr sent, Cursor f b sp jobs desc cap ptr input sent ->
    regs sent RSI = offset ptr (List.length input) ->
    U (regs sent RDX) = U cap - amount input ->
    exists stop p, Delivered act b sp ptr input [] sent stop p.

Inductive Stream (act : ReadService) (grow : Allocator) (f : file) (b : Z)
  (sp : nat) (jobs desc : word) :
  word -> word -> list byte -> data -> Bits -> list byte -> word -> data -> Bits -> Prop :=
| EndStream : forall cap ptr xs sent bits stop p out,
    Cursor f b sp jobs desc cap ptr xs sent ->
    Delivered act b sp ptr xs [] sent stop p ->
    drive readExecute 8 (State stop p) bits =
      Some (State out (site b 2633360),twice bits) ->
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498697)) ->
    Stream act grow f b sp jobs desc cap ptr xs sent bits xs ptr out (twice bits)
| MoreStream : forall cap ptr xs sent bits ys stop p cap' ptr' next later input result out rest,
    Cursor f b sp jobs desc cap ptr xs sent ->
    Delivered act b sp ptr xs ys sent stop p ->
    Nonempty ys -> amount ys <= U (regs sent RDX) ->
    Continue grow f b sp jobs desc cap ptr (xs ++ ys) stop p bits cap' ptr' next later ->
    Stream act grow f b sp jobs desc cap' ptr' (xs ++ ys) next later input result out rest ->
    Stream act grow f b sp jobs desc cap ptr xs sent bits input result out rest.

Local Opaque W U store load readExecute.

Theorem consume_all act grow f b sp jobs desc input :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Grows grow f b sp jobs desc input ->
  Feeds act f b sp jobs desc input -> Eof act f b sp jobs desc input ->
  amount input < halfModulus ->
  forall n cap ptr xs pending sent bits,
    (List.length pending < n)%nat -> input = xs ++ pending ->
    Cursor f b sp jobs desc cap ptr xs sent ->
    exists result out rest, Stream act grow f b sp jobs desc cap ptr xs sent bits input result out rest /\
      CloseAtCall false f b sp jobs desc (used input) result out /\
      BytesAt (dmem out) result input.
Proof.
  intros Low Above Top File Alloc Service Ended Limit n. induction n as [|n IH];
    intros cap ptr xs pending sent bits Bound Whole Ready; [lia|].
  pose proof Ready as (Request & Base & Space & Fit).
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Request Fit) as [Dest Count].
  destruct pending as [|x tail].
  - rewrite app_nil_r in Whole. subst xs.
    destruct (Ended cap ptr sent Ready Dest Count) as (stop & p & Reply).
    destruct (end_request f b sp jobs desc cap ptr input sent stop p bits
      Low Above Top (proj1 (proj1 File)) Space Fit Request (proj2 Reply))
      as (out & Run & Close & Write & Bytes).
    exists ptr,out,(twice bits). split.
    + exact (EndStream act grow f b sp jobs desc cap ptr input sent bits stop p out Ready Reply Run Write).
    + exact (conj Close Bytes).
  - destruct (Service cap ptr xs (x :: tail) sent Whole ltac:(discriminate) Ready Dest Count)
      as (ys & suffix & stop & p & Split & Pos & Size & Reply).
    assert (Rest : input = (xs ++ ys) ++ suffix) by (rewrite Whole, Split, app_assoc; reflexivity).
    assert (Less : (List.length suffix < n)%nat).
    { rewrite Split, app_length in Bound. unfold Nonempty in Pos. lia. }
    destruct (next_read grow f b sp jobs desc cap ptr input xs sent ys suffix stop p bits
      Low Above Top File Alloc Rest Limit Ready (proj2 Reply) Pos Size)
      as (cap' & ptr' & next & later & Step & More).
    destruct (IH cap' ptr' (xs ++ ys) suffix next later Less Rest More)
      as (result & out & rest & Trace & Close & Bytes).
    exists result,out,rest. split.
    + exact (MoreStream act grow f b sp jobs desc cap ptr xs sent bits ys stop p
        cap' ptr' next later input result out rest Ready Reply Pos Size Step Trace).
    + exact (conj Close Bytes).
Qed.

Theorem growing_input act grow finish f b sp jobs path desc cap ptr input sent bits :
  0 <= b -> 2642696+b <= U ptr -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Below sp ptr cap -> amount input < halfModulus ->
  FirstRead f b sp jobs path desc cap ptr sent ->
  Grows grow f b sp jobs desc input ->
  Feeds act f b sp jobs desc input -> Eof act f b sp jobs desc input ->
  (forall result, Finishes finish f b sp jobs desc result input) ->
  exists result out rest stop p d,
    Stream act grow f b sp jobs desc cap ptr [] sent bits input result out rest /\
    CloseAtCall false f b sp jobs desc (used input) result out /\ BytesAt (dmem out) result input /\
    finish (State out (site b 2633360)) (State stop p) /\
    CloseFrame b sp out stop p /\ PrefixFrame result input (dmem out) (dmem stop) /\
    drive readExecute 1 (State stop p) rest = Some (State d (site b 1498697),rest) /\
    InputReady f b sp jobs (used input) result d /\ BytesAt (dmem d) result input.
Proof.
  intros Low Base Top File Space Limit (First & _ & _ & _ & [Positive _]) Alloc Service Ended Close.
  assert (Above : 2642696+b <= Z.of_nat sp) by (unfold Below in Space; lia).
  assert (Start : Cursor f b sp jobs desc cap ptr [] sent).
  { split.
    - split; [exact First|]. intros [|i] x E; discriminate.
    - split; [exact Base|]. split; [exact Space|]. change (0 < U cap). lia. }
  destruct (consume_all act grow f b sp jobs desc input Low Above Top File Alloc Service Ended Limit
    (Datatypes.S (List.length input)) cap ptr [] input sent bits ltac:(lia) eq_refl Start)
    as (result & out & rest & Trace & Req & Bytes).
  destruct (Close result out Req Bytes) as (stop & p & Event & Frame & Same).
  destruct (close_return false f b sp jobs desc (used input) result out stop p rest
    Low Above Top Req Frame ltac:(discriminate)) as (d & Ret & Ready & Mem & _).
  exists result,out,rest,stop,p,d. split; [exact Trace|]. split; [exact Req|]. split; [exact Bytes|].
  split; [exact Event|]. split; [exact Frame|]. split; [exact Same|].
  split; [exact (lift_close _ _ _ _ Ret)|]. split; [exact Ready|].
  rewrite Mem. exact (frame_bytes _ _ _ _ Bytes Same).
Qed.

End X64MainGrowLoop.
Print Assumptions X64MainGrowLoop.consume_all X64MainGrowLoop.growing_input.
