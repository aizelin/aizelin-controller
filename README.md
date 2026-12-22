# aizelin-controller

**Français** · [English](README.en.md)

Projet 4 d'Aizelin : un filtre de sûreté pour un chariot sur une piste, prouvé en Rocq, en bedrock2 (RV32IM). Licence [Apache-2.0](LICENSE).

## État
`spec/Controller.v` : modèle entier (plante, distance d'arrêt, filtre) et preuves, sans axiome :
- `filter_safe`, `run_in_track` : quelle que soit la commande nominale et la perturbation admissible, le chariot reste sur la piste.
- `filter_minimal` : le filtre n'intervient que si une perturbation admissible ferait sortir de l'invariant.
- `safe_iff_viable` : l'invariant est exactement l'ensemble des états d'où une loi de commande bornée peut tenir la piste.

`spec/TestController.v` : exécutions calculées (`vm_compute`), et sorties de piste pour deux gardes affaiblies.

`src/ControllerCode.v` : le filtre en bedrock2, 241 instructions RV32IM (964 octets). Preuve de conformité : `proofs/CtlStep.v`.

Détails : [docs/conception.md](docs/conception.md).

## Compilation
Sous Linux ou WSL, Rocq 9.2 :
- `bash scripts/build.sh` : modèle et preuves du modèle.
- `bash scripts/build-impl.sh` : bedrock2, avec `DEPS` pointant un bedrock2 construit (commit f3d6551, avec coqutil et riscv-coq).
- `bash tools/test/run.sh` : test croisé sous qemu-user (18 000 pas identiques au modèle).

## Limites
Modèle discret : pas de dynamique continue, de latence ni de bruit de capteur. Paramètres bornés pour l'arithmétique 32 bits (L ≤ 32767, U ≤ 8191). La chaîne s'arrête au code bedrock2 et au compilateur prouvé ; pas d'exécution sur le processeur Aizelin lui-même.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
