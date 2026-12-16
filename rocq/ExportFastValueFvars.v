(** Every successful Fast scan passes through applyRecord. Preserve the
    expression and declaration predicates for a line, a partial feed,
    an entire buffer and any sequence of input chunks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ExportLocated
  ScanCursorResult ScanFastLine ScanFastNewline ExportFastDriver ExportValueFvars.
Import ListNotations ScanTypes ScanCursorResult ExportValueFvars.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ExportFastValueFvars.
Local Opaque ScanFastLine.scanLineFwd ScanFastNewline.newlineFrom ExportC.applyLine.
Lemma record st number r next :
  Valid st -> ExportFastDriver.applyRecord st number r = inr next -> Valid next.
Proof.
  intros Good Run. unfold ExportFastDriver.applyRecord in Run.
  destruct (ExportC.applyLine st r) as [reason|s] eqn:Read; [discriminate|].
  injection Run as Eq. subst next. exact (apply_line _ _ _ Good Read).
Qed.
Lemma last width st b i number next :
  Valid st -> ExportFastDriver.applyFinalLine width st b i number = inr next -> Valid next.
Proof.
  intros Good Run. unfold ExportFastDriver.applyFinalLine in Run.
  destruct (ScanFastLine.scanLineFwd width b i) as [r j|tag position]; [|discriminate].
  exact (record _ _ _ _ Good Run).
Qed.
Lemma feed fuel width st b i number next lineNo endpoint :
  Valid st ->
  ExportFastDriver.feedFuel width fuel st b i number = inr (next,lineNo,endpoint) ->
  Valid next.
Proof.
  revert st i number. induction fuel as [|fuel IH];intros st i number Good Run.
  - cbn [ExportFastDriver.feedFuel] in Run. injection Run as Eq _ _. subst next. exact Good.
  - cbn [ExportFastDriver.feedFuel] in Run.
    destruct (i <? List.length b);[|injection Run as Eq _ _;subst next;exact Good].
    destruct (ScanFastLine.scanLineFwd width b i) as [r j|tag position].
    + destruct (j =? 0);[injection Run as Eq _ _;subst next;exact Good|].
      destruct (ExportFastDriver.applyRecord st (S number) r) as [reason|mid] eqn:Applied;
        [discriminate|].
      destruct (i <? j);[|discriminate].
      exact (IH mid j (S number) (record _ _ _ _ Good Applied) Run).
    + destruct (ScanFastNewline.newlineFrom width b i);[discriminate|].
      injection Run as Eq _ _. subst next. exact Good.
Qed.
Theorem bytes width b final :
  ExportFastDriver.parseBytesAt width b = inr final -> Valid final.
Proof.
  unfold ExportFastDriver.parseBytesAt. destruct (width <=? List.length b);[discriminate|].
  unfold ExportFastDriver.finishChunk.
  destruct (ExportFastDriver.feedChunk width StateD_init b 0 0)
    as [reason|[[next lineNo] endpoint]] eqn:Fed;[discriminate|].
  pose proof (feed (List.length b - 0) width StateD_init b 0 0 next lineNo endpoint initial Fed)
    as Good.
  destruct (endpoint <? List.length b).
  - exact (last width next b endpoint (S lineNo) final Good).
  - intro Run. injection Run as Eq. subst final. exact Good.
Qed.
Lemma chunks input width st carry number total final :
  Valid st -> ExportFastDriver.chunks width st carry number total input = inr final -> Valid final.
Proof.
  revert st carry number total. induction input as [|buffer rest IH];
    intros st carry number total Good Run.
  - cbn [ExportFastDriver.chunks] in Run. unfold ExportFastDriver.chunkFinish in Run.
    destruct carry as [|c carry].
    + injection Run as Eq. subst final. exact Good.
    + exact (last _ _ _ _ _ _ Good Run).
  - cbn [ExportFastDriver.chunks] in Run. unfold ExportFastDriver.chunkStep in Run.
    destruct (width <=? total + List.length buffer);[discriminate|].
    set (b := match carry with [] => buffer | _ => carry ++ buffer end) in Run.
    destruct (ExportFastDriver.feedChunk width st b 0 number) as [reason|[[next lineNo] endpoint]] eqn:Fed;
      [discriminate|].
    pose proof (feed (List.length b - 0) width st b 0 number next lineNo endpoint Good Fed) as After.
    exact (IH next (skipn endpoint b) lineNo (total + List.length buffer) After Run).
Qed.
Theorem parsed_chunks width input final :
  ExportFastDriver.parseChunksAt width input = inr final -> Valid final.
Proof. exact (chunks input width StateD_init [] 0 0 final initial). Qed.
End ExportFastValueFvars.
