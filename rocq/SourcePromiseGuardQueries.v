(** The actual short-circuit plain resolution walk and literal-support
    guards expressed as deferred queries. Reads occur only in branches
    the source evaluates. Recursive free-variable annotations and all
    literal support names retain their source order. This is the plain
    reference walk; cache/exclusivity effects remain separately modeled. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex CachedGuards CachedIndexedInference
 CoreLiteralGuards SourcePromiseQueryProgram SourceDeferredPromiseTrace SourceDeferredPromiseLookup
 SourcePromiseArrayHistory SourceWorkerView SourceDeferredBase.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseGuardQueries.
Module Q:=SourcePromiseQueryProgram.
Definition test name predicate:=Q.constant bool name(fun ci=>Q.ret bool(predicate ci)).
Definition known name:=test name(@isSome ConstantInfo).
Definition andThen(first second:Q.Program bool):=Q.bind bool bool first(fun value=>if value then second else Q.ret bool false).
Fixpoint allKnown names:Q.Program bool:=match names with
 |[]=>Q.ret bool true|name::rest=>andThen(known name)(allKnown rest)end.
Fixpoint resolution e:Q.Program bool:=match e with
 |EBVar _|ESort _=>Q.ret bool true
 |EConst name _=>known name
 |EFVar _ ty=>resolution ty
 |EApp first second|ELam first second|EForall first second=>andThen(resolution first)(resolution second)
 |ELet ty value body=>andThen(andThen(resolution ty)(resolution value))(resolution body)
 |EProj name _ sub=>andThen(known name)(resolution sub)
 |ELit(LitNat _)=>allKnown[natName;natZeroName;natSuccName]
 |ELit(LitStr _)=>allKnown InductiveBlocks.litGuardNames end.
Definition natSupport:=andThen(andThen(test natName CoreLiteralGuards.natIndOk)
 (test natZeroName CoreLiteralGuards.natZeroOk))(test natSuccName CoreLiteralGuards.natSuccOk).
Definition strSupport:=andThen(andThen(andThen(andThen(andThen(andThen(andThen natSupport
 (test CoreLiteralGuards.stringName CoreLiteralGuards.stringTyOk))(test stringOfListName CoreLiteralGuards.stringOfListTyOk))
 (test listName CoreLiteralGuards.listTyOk))(test listNilName CoreLiteralGuards.listNilTyOk))
 (test listConsName CoreLiteralGuards.listConsTyOk))(test charName CoreLiteralGuards.charTyOk))
 (test charOfNatName CoreLiteralGuards.charOfNatTyOk).
Theorem test_exact constants tables name predicate:Q.interpret bool(test name predicate)constants tables=predicate(constants name).
Proof. reflexivity. Qed.
Theorem and_exact constants tables first second:Q.interpret bool(andThen first second)constants tables=
 Q.interpret bool first constants tables&&Q.interpret bool second constants tables.
Proof.
 unfold andThen;rewrite Q.bind_interpret;destruct(Q.interpret bool first constants tables);reflexivity.
Qed.
Theorem all_exact constants tables names:Q.interpret bool(allKnown names)constants tables=forallb(fun n=>isSome(constants n))names.
Proof. induction names;[reflexivity|cbn[allKnown forallb];rewrite and_exact,IHnames;reflexivity]. Qed.
Theorem resolution_exact fe e:Q.interpret bool(resolution e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.constsResolveFP fe e.
Proof.
 induction e;cbn[resolution CachedGuards.constsResolveFP];try reflexivity;try exact IHe;
 try(rewrite !and_exact;rewrite ?IHe1,?IHe2,?IHe3,?IHe;reflexivity).
 destruct l;apply all_exact.
Qed.
Theorem nat_exact fe:Q.interpret bool natSupport(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedIndexedInference.natLitSupportedF fe.
Proof. unfold natSupport,CachedIndexedInference.natLitSupportedF;rewrite !and_exact;reflexivity. Qed.
Theorem str_exact fe:Q.interpret bool strSupport(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedIndexedInference.strLitSupportedF fe.
Proof. unfold strSupport,CachedIndexedInference.strLitSupportedF;rewrite !and_exact,nat_exact;reflexivity. Qed.
Theorem completed_resolution hash base below e states events value out:
 Q.Runs hash base below bool(resolution e)states events value out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 CachedGuards.constsResolveFP(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)e=value.
Proof.
 intros Run Good;rewrite<-resolution_exact.
 transitivity(Q.interpret bool(resolution e)(SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply Q.completed;[exact Run|exact Good].
Qed.
End SourcePromiseGuardQueries.
Print Assumptions SourcePromiseGuardQueries.resolution_exact.
Print Assumptions SourcePromiseGuardQueries.completed_resolution.
