(** Peel only the metadata immediately inside the outer lambda. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology.
From Live Require Metadata Suspend.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint count y := match y with EMData u=>S (count u) | _=>0 end.
Fixpoint bare y := match y with EMData u=>bare u | _=>y end.
Definition strip d :=
  match d with
  | Build_declaration i [] ty (Some (ELam j b a y)) DDefinition h=>
      row i ty h (Some (ELam j b a (bare y)))
  | _=>d
  end.
Definition erase (env:environment):=map strip env.
Definition depth env n :=
  match find_decl n env with
  | Some (Build_declaration _ [] _ (Some (ELam _ _ _ y)) DDefinition _)=>count y
  | _=>0
  end.
Definition binds env n h y :=
  exists i ty hint j b a,find_decl n env=
    Some (row i ty hint (Some (ELam j b a (Metadata.layers h y)))).
