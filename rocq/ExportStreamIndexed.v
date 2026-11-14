(** The source indexed Array record loop, with its exact size guard and
    increasing index, refines the ordered list loop used by scan/apply fusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Frontend ScanTypes ExportLocated ExportFastDriver ExportStreamScan.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportStreamIndexed.
Fixpoint applyFuel fuel st(rs:list LineRec)k number:ExportLocated.Result(StateD*nat):=match fuel with
 |0=>inr(st,number)
 |S fuel=>if k<?length rs then
   match ExportFastDriver.applyRecord st(S number)(nth k rs LRBlank)with
   |inl reason=>inl reason|inr next=>applyFuel fuel next rs(S k)(S number)end
   else inr(st,number)end.
Definition applyRecs st rs k number:=applyFuel(length rs-k)st rs k number.
Lemma drop_head A(k:nat)(rs:list A)default:k<length rs->
 skipn k rs=nth k rs default::skipn(S k)rs.
Proof.
 revert rs;induction k as[|k IH];intros[|r rs]Bound;cbn[length]in Bound;try lia.
 - reflexivity.
 - cbn[skipn nth];apply IH;lia.
Qed.
Theorem fuel_list fuel:forall st rs k number,length rs-k<=fuel->
 applyFuel fuel st rs k number=ExportStreamScan.applyList st(skipn k rs)number.
Proof.
 induction fuel as[|fuel IH];intros st rs k number Enough.
 - rewrite skipn_all2 by lia;reflexivity.
 - cbn[applyFuel];destruct(k<?length rs)eqn:Inside.
   + apply Nat.ltb_lt in Inside;rewrite drop_head with(default:=LRBlank)by assumption.
     cbn[ExportStreamScan.applyList];destruct(ExportFastDriver.applyRecord st(S number)(nth k rs LRBlank));[reflexivity|].
     apply IH;lia.
   + apply Nat.ltb_ge in Inside;rewrite skipn_all2 by lia;reflexivity.
Qed.
Theorem apply_list st rs k number:applyRecs st rs k number=ExportStreamScan.applyList st(skipn k rs)number.
Proof. apply fuel_list;lia. Qed.
Theorem source st rs k number:applyRecs st rs k number=
 if k<?length rs then match ExportFastDriver.applyRecord st(S number)(nth k rs LRBlank)with
 |inl reason=>inl reason|inr next=>applyRecs next rs(S k)(S number)end else inr(st,number).
Proof.
 rewrite apply_list;destruct(k<?length rs)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite drop_head with(default:=LRBlank)by assumption.
   cbn[ExportStreamScan.applyList];destruct(ExportFastDriver.applyRecord st(S number)(nth k rs LRBlank));[reflexivity|].
   apply eq_sym;apply apply_list.
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by lia;reflexivity.
Qed.
Definition applyScanned st sc number:=match applyRecs st(ExportStreamScan.records sc)0 number with
 |inl reason=>inl reason|inr(next,n)=>ExportStreamScan.finish next n(ExportStreamScan.stop sc)end.
Theorem scanned st sc number:applyScanned st sc number=ExportStreamScan.applyScanned st sc number.
Proof. unfold applyScanned,ExportStreamScan.applyScanned;rewrite apply_list;reflexivity. Qed.
End ExportStreamIndexed.
Print Assumptions ExportStreamIndexed.source.
Print Assumptions ExportStreamIndexed.scanned.
