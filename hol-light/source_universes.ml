(* Concrete option-valued universe procedures for the graded source rules. *)
open Level_compare;;
open Source_judgments;;
let source_ueq = new_definition `source_ueq u v <=> uc_equiv u v = SOME T`;;
let source_ueqs = new_definition `source_ueqs us vs <=> uc_equivList us vs = SOME T`;;
let SOURCE_UNIVERSES = prove
 (`SourceUniverseSound source_ueq source_ueqs`,
  REWRITE_TAC[SourceUniverseSound; source_ueq; source_ueqs] THEN
  MESON_TAC[UC_EQUIV_SOUND; UC_EQUIVLIST_SUBSTFN]);;
let SOURCE_CONCRETE_KERNEL_SOUND = end_itlist CONJ
 (List.map (fun th -> SIMP_RULE[SOURCE_UNIVERSES]
   (SPECL [`source_ueq`; `source_ueqs`] th)) (CONJUNCTS SOURCE_KERNEL_SOUND));;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE UNIVERSES VERIFIED] %s\n%!" name)
  ["SOURCE_UNIVERSES",SOURCE_UNIVERSES; "SOURCE_CONCRETE_KERNEL_SOUND",SOURCE_CONCRETE_KERNEL_SOUND];;
