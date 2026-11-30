(** The checked constructor facts discharge exactly one source orderTypeCtors
    step; composing a checked tail preserves the source record order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC.
Import ListNotations Syntax Frontend ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSource.
Theorem checked_constructor_cons raw params allNames allRecords owner name names ordinal record rest:
 ExportC.findLastCtor name allNames allRecords=Some record->
 (match ctorCidx record with None=>True|Some ci=>ci=ordinal end)->
 (match ctorInduct record with None=>True|Some id=>table_get(st_names raw)id=Some owner end)->
 (exists value,table_get(st_exprs raw)(cvType(ctorCV record))=Some value/\
  params+ctorNumFields record=ExportC.indPiTeleLen value)->
 ExportC.orderTypeCtors(ExportC.stateLk raw)params allNames allRecords owner names(S ordinal)=inr rest->
 ExportC.orderTypeCtors(ExportC.stateLk raw)params allNames allRecords owner(name::names)ordinal=inr(record::rest).
Proof.
 intros Selected Index Owner[value[TypeRead Fields]]Tail;cbn[ExportC.orderTypeCtors];rewrite Selected.
 destruct(ctorCidx record)as[ci|];[subst ci;rewrite Nat.eqb_refl|];cbn[ExportC.bind];
 destruct(ctorInduct record)as[id|];cbn[ExportC.stateLk ExportC.name ExportC.expr];unfold ExportC.lookup;
 try(match type of Owner with _ = _=>rewrite Owner end);cbn[ExportC.bind];
 try rewrite Syntax.Name_eqb_refl;cbn[ExportC.bind];rewrite TypeRead;cbn[ExportC.bind];
 rewrite Fields,Nat.eqb_refl;cbn[ExportC.bind];rewrite Tail;reflexivity.
Qed.
Theorem checked_constructor_single raw params allNames allRecords owner name ordinal record:
 ExportC.findLastCtor name allNames allRecords=Some record->
 (match ctorCidx record with None=>True|Some ci=>ci=ordinal end)->
 (match ctorInduct record with None=>True|Some id=>table_get(st_names raw)id=Some owner end)->
 (exists value,table_get(st_exprs raw)(cvType(ctorCV record))=Some value/\
  params+ctorNumFields record=ExportC.indPiTeleLen value)->
 ExportC.orderTypeCtors(ExportC.stateLk raw)params allNames allRecords owner[name]ordinal=inr[record].
Proof. intros Selected Index Owner Fields;eapply checked_constructor_cons;try eassumption;reflexivity. Qed.
End AguaLFrontInductiveCtorSource.
Print Assumptions AguaLFrontInductiveCtorSource.checked_constructor_cons.
