(** A recursive row's actual motive slot is the motive of its generated
    callee. The class-index/recursor-index distinction is resolved by the
    executed classRecOf lookup, including repeated class recursors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping HoleMono
  GeneratedCallData GeneratedCallRun GeneratedCalleeSelection GeneratedClassMinor GeneratedPrefixReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRowMotive.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem checked:forall g rd gens x fvs ws i t tele name pos,
  length gens=length(readClasses rd)->classRecOf(readClasses rd)gens t=Some name->
  motiveSlot(mkClassRead(genSlots g)[])t=Some pos->
  forall xs fs base,length xs=length(genPrefix g)->length fs=ctorNumFields x->genNumParams g+pos<length xs->
  interp cval env phi(HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))
    (readAt(length(genPrefix g)+ctorNumFields x)(motVar g t))=
  GeneratedClassMinor.motiveValue C M g rd xs(GeneratedCallData.callee(GeneratedCallData.row g rd x fvs ws(i,(t,tele)))).
Proof.
  intros g rd gens x fvs ws i t tele name pos size called motive xs fs base prefixCount fieldCount bound.
  destruct(GeneratedCalleeSelection.actual rd gens t name size called)as[calleeBound[calleeAt named]].
  transitivity(nth(genNumParams g+pos)xs(P.pt C M)).
  - pose proof(GeneratedPrefixReading.motive_value C M H cval env phi g t pos motive xs fs base bound)as reading.
    rewrite prefixCount,fieldCount in reading;exact reading.
  - symmetry.
  unfold GeneratedClassMinor.motiveValue,GeneratedClassMinor.motivePosition;cbn[GeneratedCallData.row GeneratedCallData.callee fst snd].
  unfold GeneratedCallData.classOf;rewrite(nth_error_nth _ _ 0 calleeAt),motive;reflexivity.
Qed.
End Reading.
End GeneratedRowMotive.
Print Assumptions GeneratedRowMotive.checked.
