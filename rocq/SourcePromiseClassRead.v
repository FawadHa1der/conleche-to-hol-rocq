(** The actual generated recursor class reader requests an outside
    former's parameter count only at its encountered motive slot. Minor
    slots, malformed telescopes and pure recursor indexing retain source order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor SourceIndex
 SourceDiagnosticRecTargets SourcePromiseQueryProgram SourcePromiseOption.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors.
Unset Implicit Arguments.
Module SourcePromiseClassRead.
Module Q:=SourcePromiseQueryProgram.
Module O:=SourcePromiseOption.
Module B:=InductiveBlocks.
Module D:=BlockRecursors.
Definition parameterCount p i:Q.Program nat:=if Name_mem i(B.memberNames p)then Q.ret _ (B.bs_nP p)
 else Q.constant _ i(fun found=>Q.ret _ (match found with Some(CIInd _ caps)=>caps_nparams caps|_=>0 end)).
Definition sourceSlot nPc np motPos d dom:=match piResult dom with
 |ESort _=>optionBind(lastOpt(fst(B.piBinders dom)))(fun mdom=>match getAppFn mdom with
 |EConst i us=>Some(Motive(mkClassKey i us(firstn(nPc i)(getAppArgs mdom))))|_=>None end)
 |_=>classReadMinor np motPos d dom end.
Definition slot(nPc:Name->Q.Program nat)np motPos d dom:O.Program ClassSlot:=match piResult dom with
 |ESort _=>match lastOpt(fst(B.piBinders dom))with
 |Some mdom=>match getAppFn mdom with
 |EConst i us=>Q.bind nat _ (nPc i)(fun count=>O.pure(Some(Motive(mkClassKey i us(firstn count(getAppArgs mdom))))))
 |_=>O.pure None end|None=>O.pure None end
 |_=>O.pure(classReadMinor np motPos d dom)end.
Fixpoint slots nPc np n motPos d e:O.Program(list ClassSlot):=match n,e with
 |0,_=>O.pure(Some [])|S n,EForall dom body=>O.bind(slot nPc np motPos d dom)(fun current=>
 let motPos':=match current with Motive _=>motPos++[d-np]|_=>motPos end in
 O.bind(slots nPc np n motPos'(S d)(instantiate1 body(EFVar d dom)0))(fun rest=>O.pure(Some(current::rest))))
 |_,_=>O.pure None end.
Definition read np nPc recs:O.Program ClassRead:=match hd_error recs with
 |None=>O.pure None|Some rc0=>match openPisAtFvars np(cv_type(B.rs_cvR rc0))0 with
 |None=>O.pure None|Some q=>O.bind(slots nPc np(B.rs_rP rc0-np)[]np(snd q))(fun found=>
 let motPos:=filter(fun s=>match nth_error found s with Some(Motive _)=>true|_=>false end)(seq 0(length found))in
 O.pure(optionBind(optionMapM(fun rc=>optionBind(openPisAtFvars(S(B.rs_mI rc))(cv_type(B.rs_cvR rc))0)(fun q=>
 match getAppFn(snd q)with EFVar p _=>classOfMotiveVar np motPos p|_=>None end))recs)
 (fun cls=>Some(mkClassRead found cls))))end end.
Theorem count_same fe p i:Q.interpret _ (parameterCount p i)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 SourceDiagnosticRecTargets.classNPcOf p fe i.
Proof. unfold parameterCount,SourceDiagnosticRecTargets.classNPcOf;destruct(Name_mem i(B.memberNames p));reflexivity. Qed.
Section Reader.
Variable fe:SourceIndex.Indexed.
Variables(nPc:Name->Q.Program nat)(source:Name->nat).
Hypothesis Counts:forall i,Q.interpret _ (nPc i)(SourceIndex.find fe)(SourceIndex.rawTable fe)=source i.
Theorem slot_same np motPos d dom:O.Same fe(slot nPc np motPos d dom)(sourceSlot source np motPos d dom).
Proof.
 unfold slot,sourceSlot;destruct(piResult dom);try reflexivity.
 destruct(lastOpt(fst(B.piBinders dom)))as[mdom|];cbn[optionBind];[destruct(getAppFn mdom)|];try reflexivity.
 unfold O.Same;rewrite Q.bind_interpret,Counts;reflexivity.
Qed.
Theorem slots_same n:forall np motPos d e,O.Same fe(slots nPc np n motPos d e)(D.classReadSlots source np n motPos d e).
Proof.
 induction n;intros np motPos d e;[reflexivity|destruct e;try reflexivity].
 cbn[slots D.classReadSlots].
 apply O.bind_same;[apply slot_same|intro current].
 apply O.bind_same;[apply IHn|intro;reflexivity].
Qed.
Theorem read_same np recs:O.Same fe(read np nPc recs)(D.classRead np source recs).
Proof.
 unfold read,D.classRead;destruct(hd_error recs)as[rc0|];[|reflexivity].
 cbn[optionBind];destruct(openPisAtFvars np(cv_type(B.rs_cvR rc0))0)as[q|];[|reflexivity].
 cbn[optionBind];apply O.bind_same;[apply slots_same|intro;reflexivity].
Qed.
End Reader.
Theorem exact fe p:O.Same fe(read(B.bs_nP p)(parameterCount p)(B.bs_recs p))
 (D.classRead(B.bs_nP p)(SourceDiagnosticRecTargets.classNPcOf p fe)(B.bs_recs p)).
Proof. apply read_same;intro;apply count_same. Qed.
End SourcePromiseClassRead.
Print Assumptions SourcePromiseClassRead.exact.
