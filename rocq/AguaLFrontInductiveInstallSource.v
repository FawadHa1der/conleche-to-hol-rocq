(** The exact three source maps used by ExportC.indBlockOf. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallSource.
Definition typeInfoOf L record:=ExportC.bind(ExportC.cvOf L(typeCV record))(fun cv=>inr(CIInd cv defaultCaps)).
Definition ctorInfoOf L record:=ExportC.bind(ExportC.cvOf L(ctorCV record))(fun cv=>inr(CICtor cv(ctorNumParams record)(ctorNumFields record))).
Definition recInfoOf L record:=ExportC.bind(ExportC.mapM(ExportC.ruleOf L)(recRules record))(fun rules=>
 ExportC.bind(ExportC.cvOf L(recCV record))(fun cv=>inr(CIRec cv
 (recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)
 (recNumParams record+recNumMotives record+recNumMinors record)rules))).
Theorem installed_block_source L tys cts rcs params types ctors recs:
 ExportC.mapM(typeInfoOf L)tys=inr types->ExportC.mapM(ctorInfoOf L)cts=inr ctors->
 ExportC.mapM(recInfoOf L)rcs=inr recs->ExportC.indBlockOf L tys cts rcs params=inr(DeclInd(types++ctors++recs)params).
Proof. intros Types Ctors Recs;unfold ExportC.indBlockOf;change (ExportC.bind(ExportC.mapM(typeInfoOf L)tys)(fun types=>ExportC.bind(ExportC.mapM(ctorInfoOf L)cts)(fun ctors=>ExportC.bind(ExportC.mapM(recInfoOf L)rcs)(fun recs=>inr(DeclInd(types++ctors++recs)params)))) = inr(DeclInd(types++ctors++recs)params)). rewrite Types;cbn[ExportC.bind];rewrite Ctors;cbn[ExportC.bind];rewrite Recs;reflexivity. Qed.
End AguaLFrontInductiveInstallSource.
Print Assumptions AguaLFrontInductiveInstallSource.installed_block_source.
