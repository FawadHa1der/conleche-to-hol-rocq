(** A selected actual constructor visit determines its table record and
    each retained field's source positivity derivation. Equal constructor
    names in other visits are irrelevant: the witness is this exact walk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosRecords
  NestedConstructorWalk NestedTelescopeLengths NestedTeleFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorVisit.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem checked:forall ops env ctx prog hi us ds names holes cs trees table,
  PosD ops env ctx(ctors prog hi us ds names holes cs)trees->
  NestedPosRecords.CtorsRec ops env ctx table prog hi us ds names holes cs->forall cv nf,In(cv,nf)cs->
  exists crest kinds fields res visits,
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD ops env ctx(tele prog hi nf 0 crest kinds fields res)visits /\
    length fields=nf /\length kinds=nf /\
    In(nestCtorNf ctx prog hi us ds cv fields res)table /\
    forall i,i<nf->exists nd input kind sub,
      nth_error fields i=Some nd /\nth_error kinds i=Some kind /\
      PosD ops env ctx(field prog(hi+i)0 input kind nd)sub.
Proof.
  intros ops env ctx prog hi us ds names holes cs trees table deriv recorded cv nf member.
  destruct(NestedConstructorWalk.selected ops env ctx _ _ deriv cv nf member)
    as[distinct[crest[ty[sv[kinds[fields[res[visits[crestRun[inferred[sorted[walk rest]]]]]]]]]]]].
  pose proof(NestedTelescopeLengths.lengths ops env ctx _ _ walk)as lengths.
  cbn[NestedTelescopeLengths.Lengths]in lengths;destruct lengths as[kindCount fieldCount].
  exists crest,kinds,fields,res,visits;split;[exact crestRun|split;[exact walk|split;[exact fieldCount|split;[exact kindCount|split]]]].
  - exact(recorded(cv,nf)member crest kinds fields res visits crestRun walk).
  - intros i bound;destruct(nth_error fields i)as[nd|]eqn:selected.
    + destruct(NestedTeleFields.selected ops env ctx _ _ walk i nd selected)as[input[kind[sub[kindFound fieldRun]]]].
      exists nd,input,kind,sub;split;[reflexivity|split;[exact kindFound|]].
      rewrite Nat.add_0_r in fieldRun;exact fieldRun.
    + apply nth_error_None in selected;lia.
Qed.
End NestedConstructorVisit.
Print Assumptions NestedConstructorVisit.checked.
