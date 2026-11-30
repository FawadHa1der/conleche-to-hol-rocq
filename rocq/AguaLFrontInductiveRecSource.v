(** Exact accepted recursor checks compose to the source validateRec step. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC.
Import ListNotations Syntax Frontend ScanTypes.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSource.
Definition SourceRecIndices rn params indices names types:=match rn with
 |Syntax.NStr owner component=>if Syntax.NameComponent_eqb component(bytes "rec")
 then ExportC.validateIndices rn owner params indices names types=inr tt else True
 |_=>True end.
Theorem checked_recursor raw record rn params nTypes nCtors expected names types:
 table_get(st_names raw)(cvName(recCV record))=Some rn->recNumParams record=params->
 recNumMotives record=nTypes->recNumMinors record=nCtors->
 (match expected with None=>True|Some flag=>recK record=flag end)->
 SourceRecIndices rn params(recNumIndices record)names types->
 ExportC.validateRec(ExportC.stateLk raw)params nTypes nCtors expected names types record=inr tt.
Proof.
 intros Name Params Types Ctors K Indices.
 unfold ExportC.validateRec;cbn[ExportC.stateLk ExportC.name];unfold ExportC.lookup;rewrite Name;cbn[ExportC.bind].
 rewrite Params,Types,Ctors,!Nat.eqb_refl;cbn[negb].
 destruct expected as[flag|];[rewrite K;destruct flag|];cbn[Bool.eqb ExportC.bind].
 all:destruct rn as[|owner component|owner number];cbn[SourceRecIndices]in Indices;try reflexivity.
 all:destruct(Syntax.NameComponent_eqb component(bytes "rec"));[exact Indices|reflexivity].
Qed.
End AguaLFrontInductiveRecSource.
Print Assumptions AguaLFrontInductiveRecSource.checked_recursor.
