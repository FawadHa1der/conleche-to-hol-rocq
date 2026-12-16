(** The external interface sees only machine data. Recover the
    identity of the callee from its row in the ELF and compute the
    output bytes for that interface from the line and reason table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFRelocations X64OutputLiterals
  X64CallHoare X64OutputPaths X64OutputReason X64OutputSteps X64OutputTagged
  X64PLTDispatch X64PLTSymbols X64OutputService AguaLStatementContract
  AguaLAbortClass AguaLELFWholeImage AguaLSourceOutput AguaLPrintedArgs AguaLELFPrintRequest.
Import ListNotations X64Words X64 X64ELFRelocations X64OutputLiterals
  X64CallHoare X64OutputPaths X64OutputReason X64OutputSteps X64OutputTagged
  X64PLTDispatch X64PLTSymbols X64OutputService AguaLStatementContract
  AguaLAbortClass AguaLELFWholeImage AguaLSourceOutput AguaLPrintedArgs AguaLELFPrintRequest.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFPrintBytes.

Definition prefix cls : list Z :=
  if cls =? 2 then [100;101;99;108;105;110;101;100]
  else if cls =? 1 then [114;101;106;101;99;116;101;100]
  else [101;114;114;111;114].

(** The empty fallback is unreachable for source evidence. The
    integer path always has the single argument 1. *)
Definition lineBytes l :=
  match l with
  | Exhausted => exhaustText ++ [10]
  | Accept => acceptText ++ [10]
  | Plain v =>
      if X64Words.eqb v (W 1) then [111;107;32;49;10] else []
  | Failure e =>
      let x := errorCode e in
      match nth_error rows (reason x) with
      | Some row => prefix (tag x) ++ separator (why x) ++ message row ++ [10]
      | None => []
      end
  end.

Lemma literal_prefix c :
  formatText c = prefix c ++ [37;115;37;115;10] /\ ~ In 37 (prefix c).
Proof.
  unfold formatText,prefix. destruct (c =? 2), (c =? 1); split; try reflexivity;
    cbn [In]; intuition discriminate.
Qed.

Local Opaque rows W U tag why reason site fileRela.
Lemma same_pointer f a b id row name :
  ImportAt f a id row name -> ImportAt f b id row name -> a = b.
Proof.
  intros [First _] [Second _].
  rewrite First in Second.
  exact (f_equal relaOffset (f_equal (fun r : option relaEntry => match r with
    | Some v => v | None => Rela 0 0 0 0 end) Second)).
Qed.

Lemma selected_pointer f d l :
  ImportAt f 2642472 17 14 printfName -> ImportAt f 2642560 29 25 putsName ->
  ImportAt f (slot d) (if putsLine l then 29 else 17)
    (if putsLine l then 25%nat else 14%nat) (if putsLine l then putsName else printfName) ->
  slot d = if putsLine l then 2642560 else 2642472.
Proof.
  intros Print Put. destruct (putsLine l); intro Found.
  - exact (same_pointer _ _ _ _ _ _ Found Put).
  - exact (same_pointer _ _ _ _ _ _ Found Print).
Qed.

Lemma output_return b entry ret fmt d out :
  OutputAt b entry ret fmt d out -> HasReturn out.
Proof.
  intros [_ [_ [SP [Read _]]]]. exists (site b ret). now rewrite SP.
Qed.

Lemma call_return d out l : CallFor 4194304 d out l -> HasReturn out.
Proof.
  destruct l as [| |v|e]; intro Call.
  - exact (output_return _ _ _ _ _ _ Call).
  - exact (output_return _ _ _ _ _ _ Call).
  - exact (output_return _ _ _ _ _ _ (proj1 Call)).
  - exact (output_return _ _ _ _ _ _ (proj1 Call)).
Qed.

Theorem invocation input pins s (value : Z -> word) l :
  SourceEvidence input pins l -> CallStrings (machine s) l ->
  pc s = value (if putsLine l then 2642560 else 2642472) ->
  Invocation value s (lineBytes l).
Proof.
  destruct l as [| |v|e]; intros Ev Args PC.
  - exact (Puts value s exhaustText PC Args).
  - exact (Puts value s acceptText PC Args).
  - destruct Ev as [One _]. subst v.
    destruct Args as [Fmt [Arg Zero]].
    unfold lineBytes. rewrite X64Words.eqb_refl.
    exact (UnsignedOne value s PC Zero Fmt Arg).
  - destruct Args as (Fmt & Sep & Zero & row & At & Class & Msg).
    unfold lineBytes. cbv zeta. rewrite At.
    destruct (literal_prefix (tag (errorCode e))) as [Format Clean].
    rewrite Format in Fmt.
    exact (TwoStrings value s _ _ _ PC Zero Clean Fmt Sep Msg).
Qed.

Theorem delivered input pins f value initial final branch out l :
  Image f -> SourceResult input pins initial final branch out l ->
  Requested f value branch out l ->
  let called := dispatched value (machine branch) out in
  HasReturn called /\ Invocation value called (lineBytes l).
Proof.
  intros (File & _ & _ & _ & _ & Names & _)
    [_ [[_ [Ev [_ Call]]] _]] [Args [_ [_ [Entry _]]]] called.
  destruct (output_imports _ _ (AguaLELFWholeImage.checker_slices_at _ _ File) Names)
    as [_ [_ [Print Put]]].
  split; [exact (call_return _ _ _ Call)|].
  refine (invocation input pins called value l Ev Args _).
  change (value (slot (machine branch)) = value (if putsLine l then 2642560 else 2642472)).
  exact (f_equal value (selected_pointer f (machine branch) l Print Put Entry)).
Qed.

End AguaLELFPrintBytes.
