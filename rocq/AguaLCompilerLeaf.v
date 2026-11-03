(** Verified leaf cases shared by upstream gen, loadInto and compileE.
    The context is the projection needed for these cases. The representation
    premises describe local/descriptor contents; none assume execution or a
    checker verdict. Complex expressions are handled by later compiler rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout AguaL.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerLeaf.
Record context := Context {
  allocation : nat -> option reg;
  globalOffset : nat -> Z;
  len8Offset : nat -> Z;
  len64Offset : nat -> Z
}.
Definition slot r off := Addr r None off.
Definition compileLeaf (ctx : context) (e : AguaL.expr) (dst : reg) : option instruction :=
  match e with
  | AguaL.Const w => Some (Mov64 (Reg dst) (Imm (S w)))
  | AguaL.Var x => Some (Mov64 (Reg dst) (RM (match allocation ctx x with
      | Some r=>Reg r | None=>Mem (slot RSP (8*Z.of_nat x)) end)))
  | AguaL.Glob g=>Some (Mov64 (Reg dst) (RM (Mem (slot R15 (globalOffset ctx g)))))
  | AguaL.Len8 a=>Some (Mov64 (Reg dst) (RM (Mem (slot R15 (len8Offset ctx a)))))
  | AguaL.Len64 a=>Some (Mov64 (Reg dst) (RM (Mem (slot R15 (len64Offset ctx a)))))
  | _=>None
  end.
Record Represents (ctx : context) (l : AguaL.state) (d : data) : Prop := {
  localsRepresented : forall x, match allocation ctx x with
    | Some r=>regs d r = AguaL.locals l x
    | None=>load 8 (dmem d) (addr d (slot RSP (8*Z.of_nat x))) = Some (U (AguaL.locals l x)) end;
  globalsRepresented : forall g,
    load 8 (dmem d) (addr d (slot R15 (globalOffset ctx g))) = Some (U (AguaL.globals (AguaL.heap l) g));
  byteLengthsRepresented : forall a,
    load 8 (dmem d) (addr d (slot R15 (len8Offset ctx a))) = Some (U (AguaL.len8 (AguaL.heap l) a));
  wordLengthsRepresented : forall a,
    load 8 (dmem d) (addr d (slot R15 (len64Offset ctx a))) = Some (U (AguaL.len64 (AguaL.heap l) (AguaL.tier0 a)))
}.
Lemma word_signed_roundtrip w : W (S w) = w.
Proof.
  unfold S. destruct (U w <? halfModulus); [apply W_U|].
  apply U_injective. rewrite U_W,Zminus_mod.
  rewrite Z.mod_same,Z.sub_0_r,Z.mod_mod by (unfold wordModulus; lia).
  now rewrite Z.mod_small by apply U_range.
Qed.
Theorem compileLeaf_correct p (h : Host p) ctx e dst i k l d v Q :
  compileLeaf ctx e dst = Some i -> AguaL.evalE e l = AguaL.Ok v ->
  Represents ctx l d -> Segment p k [Instruction i] ->
  Eventually (hostExecutable h) Q (State (setReg d dst v) (addrOf h (Datatypes.S k))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C V R H K.
  destruct e; cbn [compileLeaf] in C; try discriminate;
    cbn [AguaL.evalE] in V; inversion V; subst v; inversion C; subst i.
  - eapply ev_movRI; [eapply segment_instruction; exact H|].
    rewrite word_signed_roundtrip; exact K.
  - pose proof (localsRepresented R n) as L.
    destruct (allocation ctx n) as [r|] eqn:A; inversion C; subst.
    + eapply ev_movRR; [eapply segment_instruction; exact H|]. cbn [X64.machine]. rewrite L; exact K.
    + eapply ev_movRM; [eapply segment_instruction; exact H|exact L|]. rewrite W_U; exact K.
  - eapply ev_movRM; [eapply segment_instruction; exact H|apply byteLengthsRepresented; exact R|].
    rewrite W_U; exact K.
  - eapply ev_movRM; [eapply segment_instruction; exact H|apply wordLengthsRepresented; exact R|].
    rewrite W_U; exact K.
  - eapply ev_movRM; [eapply segment_instruction; exact H|apply globalsRepresented; exact R|].
    rewrite W_U; exact K.
Qed.
Print Assumptions compileLeaf_correct.
End AguaLCompilerLeaf.
