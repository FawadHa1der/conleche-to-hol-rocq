(** The declaration-only skeleton acts by prepending an exact delta.
    Prediction is its names in the opposite, actual push order. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts SourcePins SourceInstallSkel SourceSkelPush.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSkelAppend.
Import SourceInstallSkel.
Lemma sum np cs x y:sumCtorSkels np cs(x++y)=sumCtorSkels np cs x++y.
Proof. unfold sumCtorSkels;rewrite !SourceSkelPush.fold_cons,app_assoc;reflexivity. Qed.
Lemma inds ms:forall x y,blockIndSkels ms(x++y)=blockIndSkels ms x++y.
Proof. induction ms;intros;[reflexivity|cbn[blockIndSkels];exact(IHms(Ind(cv_name(InductiveBlocks.ms_cvT a))::x)y)]. Qed.
Lemma ctors np ms:forall x y,blockCtorSkels np ms(x++y)=blockCtorSkels np ms x++y.
Proof. induction ms;intros;[reflexivity|cbn[blockCtorSkels];rewrite sum,IHms;reflexivity]. Qed.
Lemma recs p rs:forall i x y,blockRecSkels p i rs(x++y)=blockRecSkels p i rs x++y.
Proof. induction rs;intros;[reflexivity|cbn[blockRecSkels];exact(IHrs(S i)(Recr(cv_name(InductiveBlocks.rs_cvR a))(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)::x)y)]. Qed.
Theorem shape p x y:shapeSkels p(x++y)=shapeSkels p x++y.
Proof. unfold shapeSkels;rewrite inds,ctors,recs;reflexivity. Qed.
Lemma basis kind x y:basisSkels kind(x++y)=basisSkels kind x++y.
Proof. unfold basisSkels;rewrite !SourceSkelPush.fold_cons,app_assoc;reflexivity. Qed.
Theorem declaration d x y:declCSkels d(x++y)=declCSkels d x++y.
Proof.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];cbn[declCSkels];try reflexivity.
 - destruct(Name_eqb(cv_name cv)sorryAxName||Name_eqb(cv_name cv)quotSoundName);reflexivity.
 - apply basis.
 - destruct(SourcePins.basisPinHit block);[apply basis|].
   unfold indDeclSkels;destruct(InductiveBlocks.blockParts np block);[apply shape|reflexivity].
 - destruct kind;try reflexivity;apply basis.
Qed.
Theorem delta d sk:declCSkels d sk=declCSkels d []++sk.
Proof. exact(declaration d [] sk). Qed.
Theorem names ci:map skelName(map ciSkel ci)=map ci_name ci.
Proof. rewrite map_map;apply map_ext;apply SourceInstallSkel.name. Qed.
End SourceSkelAppend.
Print Assumptions SourceSkelAppend.delta.
