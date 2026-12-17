(** Exclude both source-error alternatives at the first intern_nstr
    boundary. The compiler theorem still permits machine exhaustion.
    The same loaded image and choice stream are retained at either exit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64SetupStoreBytes X64CodeOverlay X64TextImage X64InternalImage X64InternalNstr
  X64RomStringCallBytes X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock
  X64DriverRomStringCall X64DriverRomStringExit X64NstrPush X64NstrReturn
  AguaLAbiLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLCheckerImage AguaCheckerTable.
Import X64Words X64 X64ExecutionBound X64NumericExecution X64SetupStoreBytes
  X64CodeOverlay X64TextImage X64InternalImage X64InternalNstr X64RomStringCallBytes
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64NstrPush X64NstrReturn AguaLAbiLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLCheckerImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomStringReturn.
Local Opaque nstrRun nstrPushed checkerTable checkerText.

Definition NstrResult b G input pins v final :=
  let d := machine v in let u := machine final in
  LoadedImage (checkerImage b) (dmem u) /\
  ((pc final = returnPC b /\ TPost G 0 d u /\
    MemRel G (nstrPushed input pins) (dmem u) /\ regs u RAX = W 67108864) \/
   (GPost G (frameTop d 0) d u /\ pc final = W (b + 1763538))).

Theorem nstr_return_or_exhausted b G input pins v final :
  NstrExit b G input pins v final -> NstrResult b G input pins v final.
Proof.
  intro Exit. split; [exact (proj1 Exit)|].
  destruct (nstr_exit_cases b G input pins v final Exit) as
    [[PC [Post [vs [m [Run [Memory Value]]]]]] | [Post Cases]].
  - rewrite nstr_success in Run. injection Run as Values Heap. subst vs m.
    left. exact (conj PC (conj Post (conj Memory Value))).
  - destruct Cases as [[_ [e [Error _]]] | [[_ Abort] | Exhausted]].
    + rewrite nstr_success in Error. discriminate.
    + rewrite nstr_success in Abort. discriminate.
    + right. exact (conj Post Exhausted).
Qed.

Definition NstrResultTrace b G input pins y :=
  forall bits, exists w r t v mid steps final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute steps v mid = Some (final,rest) /\
    drive numericExecute (240 + steps) y bits = Some (final,rest) /\
    NstrResult b G input pins v final.

Theorem mapped_string_return b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (NstrResultTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_string_exit b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Prefix.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [v [mid [steps [final [rest
    [Call [Body [Run Exit]]]]]]]]]]].
  exists w,r,t,v,mid,steps,final,rest.
  exact (conj Call (conj Body (conj Run
    (nstr_return_or_exhausted b G input pins v final Exit)))).
Qed.
End X64DriverRomStringReturn.
Print Assumptions X64DriverRomStringReturn.nstr_return_or_exhausted.
Print Assumptions X64DriverRomStringReturn.mapped_string_return.
