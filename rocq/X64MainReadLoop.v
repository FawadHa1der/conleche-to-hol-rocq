(** Finite sequences of successful reads fitting the current allocation.
    The service is indexed by file position and delivered bytes. Its only
    output assumptions concern the service event, RET frame, count, exact
    destination bytes and preservation of the old prefix. The CPU paths,
    request addresses and repeated CALLs are derived, not service effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64PrintGuard X64ELFMapping X64OutputSteps X64MainCloseDecode X64MainClose X64MainReadRequest
  X64MainReadEntry X64MainReadNop X64MainReadBytes X64MainReadStep AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64PrintGuard X64ELFMapping X64OutputSteps X64MainCloseDecode X64MainClose X64MainReadRequest
  X64MainReadEntry X64MainReadNop X64MainReadBytes X64MainReadStep AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadLoop.

Definition ReadService := nat -> list byte -> state -> state -> Prop.
Definition Delivered (act : ReadService) b sp ptr xs ys sent stop p :=
  act (List.length xs) ys (State sent (site b 2633392)) (State stop p) /\
  Copied b sp ptr xs ys sent stop p.

Definition Supplies act f b sp jobs desc cap ptr xs ys :=
  forall sent, PrefixRead f b sp jobs desc cap ptr xs sent ->
    regs sent RSI = offset ptr (List.length xs) ->
    U (regs sent RDX) = U cap - amount xs ->
    amount ys < U (regs sent RDX) ->
    exists stop p, Delivered act b sp ptr xs ys sent stop p.

Fixpoint Schedule act f b sp jobs desc cap ptr xs (chunks : list (list byte)) {struct chunks} : Prop :=
  match chunks with
  | [] => Supplies act f b sp jobs desc cap ptr xs []
  | ys :: tail => Supplies act f b sp jobs desc cap ptr xs ys /\
      Schedule act f b sp jobs desc cap ptr (xs ++ ys) tail
  end.

Definition Nonempty (ys : list byte) := (0 < List.length ys)%nat.
Definition nextBits (bits : Bits) := skip (skip bits).
Fixpoint restBits (chunks : list (list byte)) (bits : Bits) :=
  match chunks with
  | [] => nextBits bits
  | _ :: tail => restBits tail (nextBits bits)
  end.

Inductive Reads (act : ReadService) (f : file) (b : Z) (sp : nat) (jobs desc cap ptr : word) :
    list byte -> list (list byte) -> data -> Bits -> data -> Prop :=
| EndRead : forall xs sent bits stop p out,
    PrefixRead f b sp jobs desc cap ptr xs sent ->
    Delivered act b sp ptr xs [] sent stop p ->
    drive readExecute 8 (State stop p) bits =
      Some (State out (site b 2633360),nextBits bits) ->
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498697)) ->
    Reads act f b sp jobs desc cap ptr xs [] sent bits out
| MoreRead : forall xs ys tail sent bits stop p next out,
    Nonempty ys -> PrefixRead f b sp jobs desc cap ptr xs sent ->
    Delivered act b sp ptr xs ys sent stop p ->
    drive readExecute 14 (State stop p) bits =
      Some (State next (site b 2633392),nextBits bits) ->
    regs next RSI = offset ptr (List.length (xs ++ ys)) ->
    U (regs next RDX) = U cap - amount (xs ++ ys) ->
    dmem next = store 8 (dmem stop) (address sp) (U (site b 1498609)) ->
    Reads act f b sp jobs desc cap ptr (xs ++ ys) tail next (nextBits bits) out ->
    Reads act f b sp jobs desc cap ptr xs (ys :: tail) sent bits out.

Local Opaque W U store load readExecute closeExecute.

Lemma supplied act f b sp jobs desc cap ptr xs ys sent :
  PrefixRead f b sp jobs desc cap ptr xs sent ->
  amount (xs ++ ys) < U cap -> Supplies act f b sp jobs desc cap ptr xs ys ->
  exists stop p, Delivered act b sp ptr xs ys sent stop p.
Proof.
  intros Request Fit Service. rewrite amount_app in Fit. pose proof (amount_nonneg ys).
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Request ltac:(lia)) as [Dest Count].
  apply (Service sent Request Dest Count). rewrite Count. lia.
Qed.

Theorem consume act f b sp jobs desc cap ptr :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> Below sp ptr cap -> U cap <= halfModulus ->
  forall chunks xs sent bits,
    Forall Nonempty chunks -> amount (xs ++ List.concat chunks) < U cap ->
    PrefixRead f b sp jobs desc cap ptr xs sent ->
    Schedule act f b sp jobs desc cap ptr xs chunks ->
    exists out, Reads act f b sp jobs desc cap ptr xs chunks sent bits out /\
      CloseAtCall false f b sp jobs desc (used (xs ++ List.concat chunks)) ptr out /\
      BytesAt (dmem out) ptr (xs ++ List.concat chunks).
Proof.
  intros Low Above Top File Space Limit chunks. induction chunks as [|ys tail IH];
    intros xs sent bits Good Fit Request Service.
  - cbn [List.concat] in Fit |- *. rewrite app_nil_r in Fit |- *.
    destruct (supplied act f b sp jobs desc cap ptr xs [] sent Request
      ltac:(rewrite app_nil_r; exact Fit) Service) as (stop & p & Reply).
    destruct (end_request f b sp jobs desc cap ptr xs sent stop p bits
      Low Above Top (proj1 File) Space Fit Request (proj2 Reply))
      as (out & Run & Close & Write & Bytes).
    exists out. split.
    + exact (EndRead act f b sp jobs desc cap ptr xs sent bits stop p out Request Reply Run Write).
    + exact (conj Close Bytes).
  - cbn [List.concat] in Fit |- *. rewrite app_assoc in Fit |- *.
    apply Forall_cons_iff in Good. destruct Good as [Pos Valid].
    cbn [Schedule] in Service. destruct Service as [Now Later].
    assert (Room : amount (xs ++ ys) < U cap).
    { rewrite (amount_app (xs ++ ys) (List.concat tail)) in Fit.
      pose proof (amount_nonneg (List.concat tail)). lia. }
    destruct (supplied act f b sp jobs desc cap ptr xs ys sent Request Room Now)
      as (stop & p & Reply).
    destruct (next_request f b sp jobs desc cap ptr xs sent ys stop p bits
      Low Above Top File Space Limit Request (proj2 Reply) Pos Room)
      as (next & Run & More & Dest & Count & Write).
    destruct (IH (xs ++ ys) next (nextBits bits) Valid Fit More Later)
      as (out & Trace & Close & Bytes).
    exists out. split.
    + exact (MoreRead act f b sp jobs desc cap ptr xs ys tail sent bits stop p next out
        Pos Request Reply Run Dest Count Write Trace).
    + exact (conj Close Bytes).
Qed.

Theorem from_first act f b sp jobs path desc cap ptr chunks sent bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> Below sp ptr cap -> Forall Nonempty chunks ->
  amount (List.concat chunks) < U cap ->
  FirstRead f b sp jobs path desc cap ptr sent ->
  Schedule act f b sp jobs desc cap ptr [] chunks ->
  exists out, Reads act f b sp jobs desc cap ptr [] chunks sent bits out /\
    CloseAtCall false f b sp jobs desc (used (List.concat chunks)) ptr out /\
    BytesAt (dmem out) ptr (List.concat chunks).
Proof.
  intros Low Above Top File Space Good Fit (First & _ & _ & _ & [_ Limit]) Service.
  assert (Start : PrefixRead f b sp jobs desc cap ptr [] sent).
  { split; [exact First|]. intros [|i] x E; discriminate. }
  exact (consume act f b sp jobs desc cap ptr Low Above Top File Space Limit
    chunks [] sent bits Good Fit Start Service).
Qed.

Definition CloseService := state -> state -> Prop.
Definition Finishes (finish : CloseService) f b sp jobs desc ptr xs :=
  forall out, CloseAtCall false f b sp jobs desc (used xs) ptr out ->
    BytesAt (dmem out) ptr xs ->
    exists stop p, finish (State out (site b 2633360)) (State stop p) /\
      CloseFrame b sp out stop p /\ PrefixFrame ptr xs (dmem out) (dmem stop).

Theorem buffered_input act finish f b sp jobs path desc cap ptr chunks sent bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  LoopFile f -> Below sp ptr cap -> Forall Nonempty chunks ->
  amount (List.concat chunks) < U cap ->
  FirstRead f b sp jobs path desc cap ptr sent ->
  Schedule act f b sp jobs desc cap ptr [] chunks ->
  Finishes finish f b sp jobs desc ptr (List.concat chunks) ->
  let input := List.concat chunks in let rest := restBits chunks bits in
  exists out stop p d, Reads act f b sp jobs desc cap ptr [] chunks sent bits out /\
    CloseAtCall false f b sp jobs desc (used input) ptr out /\ BytesAt (dmem out) ptr input /\
    finish (State out (site b 2633360)) (State stop p) /\
    CloseFrame b sp out stop p /\ PrefixFrame ptr input (dmem out) (dmem stop) /\
    drive readExecute 1 (State stop p) rest = Some (State d (site b 1498697),rest) /\
    InputReady f b sp jobs (used input) ptr d /\ BytesAt (dmem d) ptr input.
Proof.
  intros Low Above Top File Space Good Fit First Service Ended input rest.
  destruct (from_first act f b sp jobs path desc cap ptr chunks sent bits
    Low Above Top File Space Good Fit First Service) as (out & Trace & Req & Bytes).
  destruct (Ended out Req Bytes) as (stop & p & Event & Frame & Same).
  destruct (close_return false f b sp jobs desc (used input) ptr out stop p rest
    Low Above Top Req Frame ltac:(discriminate)) as (d & Ret & Ready & Mem & _).
  exists out,stop,p,d. split; [exact Trace|]. split; [exact Req|]. split; [exact Bytes|].
  split; [exact Event|]. split; [exact Frame|]. split; [exact Same|].
  split; [exact (lift_close _ _ _ _ Ret)|]. split; [exact Ready|].
  rewrite Mem. exact (frame_bytes _ _ _ _ Bytes Same).
Qed.

End X64MainReadLoop.
Print Assumptions X64MainReadLoop.from_first X64MainReadLoop.buffered_input.
