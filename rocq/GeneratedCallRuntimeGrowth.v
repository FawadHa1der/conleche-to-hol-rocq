(** The nonrecursive syntax inside an actual IH lambda keeps its value
    through recursor installation and later conservative model extensions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  GeneratedCallData GeneratedCallRuntime GeneratedCallSupport SourceModelExtension ReadNameSupport
  InductiveValueTransfer HoleMono SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallRuntimeGrowth.
Section Growth.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Theorem value:forall phi row,GeneratedCallSupport.Supports env row->forall recursive rho,
  GeneratedCallRuntime.value C M H nextval next phi row recursive rho=
  GeneratedCallRuntime.value C M H cval env phi row recursive rho.
Proof.
  intros phi row[domains[indices applied]]recursive rho;unfold GeneratedCallRuntime.value.
  apply(InductiveValueTransfer.holeFam_transfer C M H nextval cval next env phi phi).
  - intros e inside frame;exact(ReadNameSupport.reading cval nextval env next
      (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)e
      (proj1(Forall_forall _ _)domains e inside)phi frame).
  - intro i;reflexivity.
  - intro args;f_equal;f_equal.
    + apply map_ext_in;intros e inside;exact(ReadNameSupport.reading cval nextval env next
        (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)e
        (proj1(Forall_forall _ _)indices e inside)phi(HoleMonotonicity.consList args rho)).
    + f_equal;exact(ReadNameSupport.reading cval nextval env next
        (SourceModelExtension.lookup _ _ _ _ extension)(SourceModelExtension.values _ _ _ _ extension)
        (GeneratedCallData.applied row)applied phi(HoleMonotonicity.consList args rho)).
Qed.
End Growth.
End GeneratedCallRuntimeGrowth.
Print Assumptions GeneratedCallRuntimeGrowth.value.
