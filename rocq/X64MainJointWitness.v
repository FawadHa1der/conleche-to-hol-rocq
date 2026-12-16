(** A single concrete choice of all service relations, with the
    fallback state built from f. Only file ranges and address bounds
    remain as premises. No call result, PLT resolver or Linux claim. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64OutputBytes X64PrintGuard X64MainTest32
  X64MainReadSize X64MainLoop X64MainLoopRun
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointImage.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64OutputBytes X64PrintGuard X64MainTest32
  X64MainReadSize X64MainLoop X64MainLoopRun
  X64MainReadNop X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainReadComplete X64MainRegionInput X64MainBufferedCall X64MainJointFrame
  X64MainJointStart X64MainJointEnd X64MainJointImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainJointWitness.

Definition FileRanges f :=
  ReadFile f /\ GrowFile f /\ RegionCode f /\ FileAt f 1495782 returnAccept.

Definition Room b sp input :=
  StackRoom b sp /\
  2642696+b + 2 * amount input <= Z.of_nat sp /\
  2642696+b + 2 * regionSize + amount input <= Z.of_nat sp.

Definition JointRun f b sp mode path desc d bits input :=
  exists ptr out closed pc rest base entry,
    ReadPath (statOne b sp) (mallocTwo b) (sample b input) (resizeSample b)
      (jointClose b sp) f b sp mode path desc input
      (initialData f b sp mode path desc d) bits ptr out closed pc rest /\
    RegionPath (jointMap b sp (amount input)) (redirect b)
      f b sp mode ptr input closed pc rest base entry /\
    Located b sp ptr input /\ Layout b sp ptr input base /\
    BytesAt (dmem closed) ptr input /\ BytesAt (dmem entry) ptr input /\
    EntryInput b sp mode ptr input base entry.

Local Opaque W U store load readExecute.

Theorem joint_run f b sp mode path desc d bits input :
  FileRanges f -> Room b sp input -> JointRun f b sp mode path desc d bits input.
Proof.
  intros (Begin & Growth & Region & File) (Stack & Resize & MapSpace).
  pose proof Stack as (Low & Above & Top).
  assert (Bound : Z.of_nat (sp+48) < wordModulus) by lia.
  assert (Limit : amount input < halfModulus) by
    (unfold halfModulus, wordModulus in *; lia).
  assert (Two : 2642696+b+2 <= Z.of_nat sp).
  { pose proof (amount_nonneg input). unfold regionSize in MapSpace. lia. }
  destruct (read_model f b sp mode desc input Low Bound File) as [Read Eof].
  exact (fallback_to_checker (statOne b sp) (mallocTwo b) (sample b input)
    (resizeSample b) (jointClose b sp) (jointMap b sp (amount input)) (redirect b)
    f b sp mode path desc (initialMemory f b sp mode)
    (initialData f b sp mode path desc d) bits input
    Low Above Bound (fallback_state f b sp mode path desc d Stack)
    Begin Growth Region Limit (one_report f b sp mode path desc Stack File)
    (two_buffer f b sp mode path desc Stack Two File) Read Eof
    (resize_model f b sp mode desc input Low Bound File Resize)
    (close_model f b sp mode desc input Stack File)
    (map_model f b sp mode input Stack MapSpace File)
    (hint_model f b sp input File)).
Qed.

(** Any completed stream whose input fills its initial capacity has a
    first real realloc request and a 10-step return to the next read. *)
Definition Expansion (grow : Allocator) f b sp mode desc cap ptr :=
  exists zs stop p bits req reply q out,
    amount zs = U cap /\
    drive readExecute 15 (State stop p) bits =
      Some (State req (site b 2633424),triple bits) /\
    Reallocation f b sp mode desc cap ptr zs req /\
    grow (State req (site b 2633424)) (State reply q) /\
    drive readExecute 10 (State reply q) (triple bits) =
      Some (State out (site b 2633392),skip (triple bits)).

Lemma continued grow f b sp mode desc cap ptr zs stop p bits cap' ptr' next later :
  Continue grow f b sp mode desc cap ptr zs stop p bits cap' ptr' next later ->
  (cap' = cap /\ ptr' = ptr) \/ Expansion grow f b sp mode desc cap ptr.
Proof.
  intro Step.
  destruct Step as [n Gap Run Write|req reply q n Exact Run Args Push Event Frame OK Back Store].
  - left. split; reflexivity.
  - right. exists zs,stop,p,bits,req,reply,q,n.
    exact (conj Exact (conj Run (conj Args (conj Event Back)))).
Qed.

Lemma full_stream act grow f b sp mode desc cap ptr xs sent bits input dest out rest :
  Stream act grow f b sp mode desc cap ptr xs sent bits input dest out rest ->
  U cap <= amount input -> Expansion grow f b sp mode desc cap ptr.
Proof.
  intro Trace. induction Trace as
    [c a prefix readState bs reply q finish Ready Reply Run Write
    |c a prefix readState bs chunk stop p cap' ptr' next later fileBytes addr finish tail
      Ready Reply Pos Bound Step Sub IH].
  - intro Full. destruct Ready as (_ & _ & _ & Fit). exfalso. lia.
  - intro Full.
    destruct (continued grow f b sp mode desc c a (prefix ++ chunk) stop p bs
      cap' ptr' next later Step) as [[SameCap SamePtr]|Grown].
    + rewrite SameCap, SamePtr in IH. exact (IH Full).
    + exact Grown.
Qed.

Definition pairInput := [B 0; B 255].

Theorem two_bytes f b sp mode path desc d bits :
  FileRanges f -> StackRoom b sp ->
  2642696+b + 2 * regionSize + 2 <= Z.of_nat sp ->
  JointRun f b sp mode path desc d bits pairInput /\
  Expansion (resizeSample b) f b sp mode desc (W 2) (arena b).
Proof.
  intros File Stack Space.
  assert (Bounds : Room b sp pairInput).
  { split; [exact Stack|]. change (2642696+b + 2 * 2 <= Z.of_nat sp /\
      2642696+b + 2 * regionSize + 2 <= Z.of_nat sp). unfold regionSize in *. lia. }
  pose proof (joint_run f b sp mode path desc d bits pairInput File Bounds) as Run.
  split; [exact Run|].
  destruct Run as (ptr & out & closed & pc & rest & base & entry & Path & _).
  destruct Path as (stat & reply & p & size & req & stop & q & sent & Body).
  cbn zeta in Body.
  destruct Body as (_ & _ & Report & _ & Read & _ & _ & Alloc & _ & _ & _ & Trace & _).
  pose proof (report_capacity b sp stat reply p size Report Read) as N.
  assert (Len : U (wanted (low reply RAX) size) <= amount pairInput).
  { change (U (wanted (low reply RAX) size) <= 2). lia. }
  pose proof (full_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trace Len) as Grown.
  assert (Cap : wanted (low reply RAX) size = W 2).
  { apply U_injective. rewrite N, U_W. reflexivity. }
  destruct Alloc as [_ [_ Event]].
  pose proof (f_equal (fun s => regs (machine s) RAX) Event) as Arena.
  change (regs stop RAX = arena b) in Arena.
  rewrite Cap, Arena in Grown. exact Grown.
Qed.

(** Explicit numerical witness for the model layout. *)
Definition demoStack := Z.to_nat 70368744177688.
Lemma demo_address : Z.of_nat demoStack = 70368744177688.
Proof. unfold demoStack. rewrite Z2Nat.id by lia. reflexivity. Qed.
Local Opaque demoStack.
Definition demoData :=
  Data (fun _ => W 0) (Flags false false false false false false)
    (fun _ => None) (fun _ => ofZ 512 0).

Lemma demo_bounds :
  StackRoom 4194304 demoStack /\
  2642696+4194304 + 2 * regionSize + 2 <= Z.of_nat demoStack.
Proof.
  unfold StackRoom, regionSize, wordModulus.
  rewrite Nat2Z.inj_add, demo_address. lia.
Qed.

Local Opaque demoData.

Theorem demo f :
  FileRanges f ->
  JointRun f 4194304 demoStack (W 1) (W 0) (W 3) demoData (fun _ => false) pairInput /\
  Expansion (resizeSample 4194304) f 4194304 demoStack (W 1) (W 3) (W 2) (arena 4194304).
Proof.
  intro File.
  exact (two_bytes f 4194304 demoStack (W 1) (W 0) (W 3) demoData (fun _ => false)
    File (proj1 demo_bounds) (proj2 demo_bounds)).
Qed.

End X64MainJointWitness.
Print Assumptions X64MainJointWitness.joint_run X64MainJointWitness.full_stream
  X64MainJointWitness.two_bytes X64MainJointWitness.demo.
