(** The actual declaration-only prediction in Cached/InstallSkel.lean.
    Metadata computed by the cores are deliberately absent. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts SourcePins SourceBasisStage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallSkel.
Module B:=InductiveBlocks.
Inductive InstallSkel:=
| Ax:Name->InstallSkel | Defn:Name->InstallSkel | Thm:Name->InstallSkel
| Ind:Name->InstallSkel | Ctor:Name->nat->nat->InstallSkel | Recr:Name->nat->nat->InstallSkel.
Definition skelName s:=match s with Ax n|Defn n|Thm n|Ind n|Ctor n _ _|Recr n _ _=>n end.
Definition ciSkel ci:=match ci with
|CIAxiom cv=>Ax(cv_name cv)|CIDefn cv _ _=>Defn(cv_name cv)|CIThm cv=>Thm(cv_name cv)
|CIInd cv _=>Ind(cv_name cv)|CICtor cv np nf=>Ctor(cv_name cv)np nf
|CIRec cv mi rp _=>Recr(cv_name cv)mi rp end.
Definition envSkels env:=map ciSkel(env_consts env).
Definition sumCtorSkels np cs sk:=fold_left(fun acc c=>Ctor(fst c)np(snd c)::acc)cs sk.
Fixpoint blockIndSkels members sk:=match members with
|[]=>sk|ms::rest=>blockIndSkels rest(Ind(cv_name(B.ms_cvT ms))::sk)end.
Fixpoint blockCtorSkels np members sk:=match members with
|[]=>sk|ms::rest=>blockCtorSkels np rest(sumCtorSkels np(map(fun c=>(cv_name(fst c),snd c))(B.ms_ctors ms))sk)end.
Fixpoint blockRecSkels p i recs sk:=match recs with
|[]=>sk|rc::rest=>blockRecSkels p(S i)rest(Recr(cv_name(B.rs_cvR rc))(B.majorIdxAt p i)(B.rulePrefixAt p i)::sk)end.
Definition shapeSkels p sk:=blockRecSkels p 0(B.bs_recs p)
 (blockCtorSkels(B.bs_nP p)(B.bs_members p)(blockIndSkels(B.bs_members p)sk)).
Definition blockSkels p:=shapeSkels(B.toBlockShape p).
Definition indDeclSkels np block sk:=match B.blockParts np block with Some p=>blockSkels p sk|None=>sk end.
Definition basisSkels kind sk:=fold_left(fun acc ci=>ciSkel ci::acc)(SourceBasisStage.declarations kind)sk.
Definition declCSkels d sk:=match d with
|DeclDefn cv _ _=>Defn(cv_name cv)::sk|DeclThm cv _=>Thm(cv_name cv)::sk
|DeclOpaque cv _=>Ax(cv_name cv)::sk
|DeclAxiom cv=>if Name_eqb(cv_name cv)sorryAxName||Name_eqb(cv_name cv)quotSoundName then sk else Ax(cv_name cv)::sk
|DeclBasis kind=>basisSkels kind sk
|DeclQuot kind _=>match kind with QType=>basisSkels BasisQuot sk|_=>sk end
|DeclInd block np=>match SourcePins.basisPinHit block with Some kind=>basisSkels kind sk|None=>indDeclSkels np block sk end end.
Definition predictSlots d:=rev(map skelName(declCSkels d [])).
Definition streamSkels ds:=fold_left(fun sk d=>declCSkels d sk)ds [].
Lemma name ci:skelName(ciSkel ci)=ci_name ci.
Proof. destruct ci;reflexivity. Qed.
Lemma rec_sort p s recs:forall i sk,blockRecSkels(B.withSort p s)i recs sk=blockRecSkels p i recs sk.
Proof. induction recs;intros;[reflexivity|cbn[blockRecSkels];apply IHrecs]. Qed.
Theorem shape_sort p s sk:shapeSkels(B.withSort p s)sk=shapeSkels p sk.
Proof. unfold shapeSkels;cbn[B.withSort B.bs_recs B.bs_members B.bs_nP];apply rec_sort. Qed.
End SourceInstallSkel.
Print Assumptions SourceInstallSkel.shape_sort.
