"use strict";

// Vectors and matrices use a right-handed model space: x toward R, y toward U, z toward F.

const NORMALS = {
  U: [0, 1, 0],
  D: [0, -1, 0],
  R: [1, 0, 0],
  L: [-1, 0, 0],
  F: [0, 0, 1],
  B: [0, 0, -1],
};

const COLORS = {
  U: "#ffd500",
  D: "#ffffff",
  F: "#009b48",
  B: "#0046ad",
  R: "#ff5800",
  L: "#c41e3a",
};

const EDGES = ["DB", "DF", "UB", "UF", "BL", "BR", "FL", "FR", "DL", "UL", "DR", "UR"];
const CORNERS = ["DBL", "DLF", "ULB", "UFL", "DRB", "DFR", "UBR", "URF"];

// Face transforms in CSS space (x right, y down, z toward the viewer).
const FACE_TRANSFORMS = {
  U: "rotateX(90deg)",
  D: "rotateX(-90deg)",
  R: "rotateY(90deg)",
  L: "rotateY(-90deg)",
  F: "",
  B: "rotateY(180deg)",
};

const SOLVE_QUARTER_MS = 100;
const SNAP_MS = 150;
const DRAG_THRESHOLD_PX = 8;

const add = (a, b) => a.map((v, i) => v + b[i]);
const scale = (a, k) => a.map((v) => v * k);
const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
const cross = (a, b) => [
  a[1] * b[2] - a[2] * b[1],
  a[2] * b[0] - a[0] * b[2],
  a[0] * b[1] - a[1] * b[0],
];
const normalize = (a) => scale(a, 1 / Math.hypot(...a));

// Right-handed rotation about a unit axis.
function rotation(axis, degrees) {
  const t = (degrees * Math.PI) / 180;
  const c = Math.cos(t);
  const s = Math.sin(t);
  const [x, y, z] = axis;
  const k = 1 - c;
  return [
    [c + x * x * k, x * y * k - z * s, x * z * k + y * s],
    [y * x * k + z * s, c + y * y * k, y * z * k - x * s],
    [z * x * k - y * s, z * y * k + x * s, c + z * z * k],
  ];
}

const multiply = (a, b) =>
  a.map((row) => [0, 1, 2].map((j) => row[0] * b[0][j] + row[1] * b[1][j] + row[2] * b[2][j]));

const apply = (m, v) => m.map((row) => dot(row, v));

function orthonormalize(m) {
  const x = normalize(m[0]);
  const y = normalize(add(m[1], scale(x, -dot(x, m[1]))));
  return [x, y, cross(x, y)];
}

// CSS flips the y axis, so a model rotation R becomes diag(1,-1,1) R diag(1,-1,1).
function cssMatrix(m) {
  const sign = [1, -1, 1];
  const e = (i, j) => m[i][j] * sign[i] * sign[j];
  return `matrix3d(${e(0, 0)},${e(1, 0)},${e(2, 0)},0,${e(0, 1)},${e(1, 1)},${e(2, 1)},0,${e(0, 2)},${e(1, 2)},${e(2, 2)},0,0,0,0,1)`;
}

const positionOf = (name) => [...name].map((letter) => NORMALS[letter]).reduce(add);

const cubeElement = document.getElementById("cube");
const scene = document.getElementById("scene");
const scrambleButton = document.getElementById("scramble");
const solveButton = document.getElementById("solve");
const status = document.getElementById("status");

const cubies = [];
const stickers = new Map();
const stickerKey = (position, face) => `${position.join(",")}${face}`;

for (let x = -1; x <= 1; x++) {
  for (let y = -1; y <= 1; y++) {
    for (let z = -1; z <= 1; z++) {
      if (x === 0 && y === 0 && z === 0) continue;
      const position = [x, y, z];
      const element = document.createElement("div");
      element.className = "cubie";
      for (const [face, normal] of Object.entries(NORMALS)) {
        const faceElement = document.createElement("div");
        faceElement.className = "face";
        faceElement.style.transform = `${FACE_TRANSFORMS[face]} translateZ(calc(var(--s) / 2))`;
        if (dot(position, normal) === 1) {
          const sticker = document.createElement("div");
          sticker.className = "sticker";
          faceElement.append(sticker);
          faceElement.dataset.face = face;
          faceElement.dataset.position = position.join(",");
          stickers.set(stickerKey(position, face), sticker);
        }
        element.append(faceElement);
      }
      cubeElement.append(element);
      cubies.push({ position, element });
    }
  }
}

function placeCubie(cubie, matrix) {
  const [x, y, z] = cubie.position;
  const translation = `translate3d(calc(var(--s) * ${x}), calc(var(--s) * ${-y}), calc(var(--s) * ${z}))`;
  cubie.element.style.transform = matrix ? `${cssMatrix(matrix)} ${translation}` : translation;
}

// Rotates the 9 cubies whose coordinate along the axis equals layer by a right-handed angle about the axis.
function rotateLayer(axis, layer, degrees) {
  const matrix = rotation(axis, degrees);
  for (const cubie of cubies) {
    if (dot(cubie.position, axis) === layer) placeCubie(cubie, matrix);
  }
}

function resetLayers() {
  for (const cubie of cubies) placeCubie(cubie, null);
}

// Idris2 encodes a Vect as nested {a1: head, a2: tail} ending in {h: 0}.
function vectToArray(vect) {
  const result = [];
  for (let node = vect; node.a2 !== undefined; node = node.a2) result.push(Number(node.a1));
  return result;
}

// Idris2 drops erased fields and represents a record with one remaining field as that field, so a cube is
// its Configuration {a1: edges, a2: corners}, each orbit is a Semi {a1: orientations, a2: positions},
// and a Permutation is its images Vect.
function paint(cube) {
  const edgeFlips = vectToArray(cube.a1.a1);
  const edgePositions = vectToArray(cube.a1.a2);
  const cornerTwists = vectToArray(cube.a2.a1);
  const cornerPositions = vectToArray(cube.a2.a2);

  for (const face of Object.keys(NORMALS)) {
    stickers.get(stickerKey(NORMALS[face], face)).style.background = COLORS[face];
  }
  // The sticker on the position's j-th face shows the piece's ((j - turn) mod n)-th letter.
  const paintPieces = (names, positions, turns, n) => {
    positions.forEach((p, piece) => {
      const at = names[p];
      const pieceName = names[piece];
      const position = positionOf(at);
      for (let j = 0; j < n; j++) {
        const letter = pieceName[(((j - turns[piece]) % n) + n) % n];
        stickers.get(stickerKey(position, at[j])).style.background = COLORS[letter];
      }
    });
  };
  paintPieces(EDGES, edgePositions, edgeFlips, 2);
  paintPieces(CORNERS, cornerPositions, cornerTwists, 3);
}

let cube = solvedCube(undefined);
let view = multiply(rotation([1, 0, 0], 25), rotation([0, 1, 0], -35));
let solving = false;
let turning = false;

function drawView() {
  cubeElement.style.transform = cssMatrix(view);
}

function updateButtons() {
  const locked = solving || turning;
  scrambleButton.disabled = locked;
  solveButton.disabled = locked;
}

function animate(from, to, duration, step) {
  return new Promise((resolve) => {
    const start = performance.now();
    const frame = (now) => {
      const t = Math.min(1, (now - start) / duration);
      const eased = t * (2 - t);
      step(from + (to - from) * eased);
      if (t < 1) requestAnimationFrame(frame);
      else resolve();
    };
    requestAnimationFrame(frame);
  });
}

// A move turns its face clockwise as seen from outside, i.e. negatively about the outward normal.
const quarterTurnsOf = (move) => ({ "": 1, "2": 2, "'": -1 })[move.slice(1)];

function moveName(face, quarterTurns) {
  return face + ["", "", "2", "'"][((quarterTurns % 4) + 4) % 4];
}

const faceOf = (normal) => Object.keys(NORMALS).find((face) => dot(NORMALS[face], normal) === 1);

// Applies a layer rotation by a multiple of 90 degrees (right-handed about axis) and repaints.
// A clockwise turn of a face is a negative rotation about its outward normal.
function finishLayerTurn(axis, layer, degrees) {
  const quarterTurns = degrees / 90;
  if (((quarterTurns % 4) + 4) % 4 === 0) {
    resetLayers();
    return;
  }
  if (layer !== 0) {
    finishTurn(moveName(faceOf(scale(axis, layer)), -layer * quarterTurns));
    return;
  }
  // The model keeps the centers fixed, so a middle-layer turn becomes the two outer layers turned the
  // other way plus the whole cube turned with the middle layer, which the view absorbs.
  cube = turnCube(moveName(faceOf(axis), quarterTurns), cube);
  cube = turnCube(moveName(faceOf(scale(axis, -1)), -quarterTurns), cube);
  view = multiply(view, rotation(axis, degrees).map((row) => row.map(Math.round)));
  drawView();
  resetLayers();
  paint(cube);
}

function finishTurn(move) {
  cube = turnCube(move, cube);
  resetLayers();
  paint(cube);
}

async function playMove(move) {
  const face = move[0];
  await animate(0, -90 * quarterTurnsOf(move), SOLVE_QUARTER_MS * Math.abs(quarterTurnsOf(move)), (d) =>
    rotateLayer(NORMALS[face], 1, d),
  );
  finishTurn(move);
}

scrambleButton.addEventListener("click", () => {
  cube = randomCube(undefined);
  paint(cube);
  status.textContent = "";
});

solveButton.addEventListener("click", async () => {
  const moves = solveCube(cube).split(" ").filter((move) => move !== "");
  if (moves.length === 0) return;
  solving = true;
  updateButtons();
  for (const [i, move] of moves.entries()) {
    status.textContent = `Move ${i + 1} / ${moves.length}: ${move}`;
    await playMove(move);
  }
  status.textContent = `Solved in ${moves.length} ${moves.length === 1 ? "move" : "moves"}`;
  solving = false;
  updateButtons();
});

// Screen direction (x right, y down) of a model direction under the current view.
function screenDirection(direction) {
  const v = apply(view, direction);
  return [v[0], -v[1]];
}

let drag = null;

// preventDefault on pointermove does not stop touch scrolling, so a vertical drag would pull the page
// down and trigger pull-to-refresh on iOS. Stopping touchmove prevents that, as cubing.js does.
scene.addEventListener("touchmove", (event) => event.preventDefault(), { passive: false });

scene.addEventListener("pointerdown", (event) => {
  if (drag) return;
  scene.setPointerCapture(event.pointerId);
  const faceElement = event.target.closest(".face[data-face]");
  const point = [event.clientX, event.clientY];
  drag =
    faceElement && !solving && !turning
      ? {
          kind: "pending",
          id: event.pointerId,
          start: point,
          face: faceElement.dataset.face,
          position: faceElement.dataset.position.split(",").map(Number),
        }
      : { kind: "view", id: event.pointerId, last: point };
  if (drag.kind === "pending") {
    turning = true;
    updateButtons();
  }
});

// Decides which layer a sticker drag turns. Moving a sticker on face n along a tangent t
// rotates positively about n × t; the layer is the one containing the sticker along that axis.
function startFaceDrag(point) {
  const normal = NORMALS[drag.face];
  const delta = [point[0] - drag.start[0], point[1] - drag.start[1]];
  const tangents = Object.values(NORMALS).filter((t) => dot(t, normal) === 0 && t.some((v) => v > 0));
  let best = null;
  for (const tangent of tangents) {
    const screen = screenDirection(tangent);
    const length = Math.hypot(...screen);
    if (length < 1e-6) continue;
    const unit = scale(screen, 1 / length);
    const score = Math.abs(dot(unit, delta));
    if (!best || score > best.score) best = { tangent, unit, score };
  }
  const axis = cross(normal, best.tangent);
  drag = {
    kind: "layer",
    id: drag.id,
    start: drag.start,
    unit: best.unit,
    axis,
    layer: dot(drag.position, axis),
    degrees: 0,
  };
}

scene.addEventListener("pointermove", (event) => {
  if (!drag || event.pointerId !== drag.id) return;
  const point = [event.clientX, event.clientY];
  if (drag.kind === "pending") {
    if (Math.hypot(point[0] - drag.start[0], point[1] - drag.start[1]) < DRAG_THRESHOLD_PX) return;
    startFaceDrag(point);
  }
  if (drag.kind === "view") {
    const dx = point[0] - drag.last[0];
    const dy = point[1] - drag.last[1];
    drag.last = point;
    view = orthonormalize(multiply(multiply(rotation([1, 0, 0], dy * 0.5), rotation([0, 1, 0], dx * 0.5)), view));
    drawView();
  } else if (drag.kind === "layer") {
    const along = dot(drag.unit, [point[0] - drag.start[0], point[1] - drag.start[1]]);
    const size = cubeElement.offsetWidth;
    drag.degrees = (along * 90) / (size * 1.5);
    rotateLayer(drag.axis, drag.layer, drag.degrees);
  }
});

async function endDrag(event) {
  if (!drag || event.pointerId !== drag.id) return;
  const ended = drag;
  drag = null;
  if (ended.kind === "layer") {
    const snapped = Math.round(ended.degrees / 90) * 90;
    await animate(ended.degrees, snapped, SNAP_MS, (d) => rotateLayer(ended.axis, ended.layer, d));
    finishLayerTurn(ended.axis, ended.layer, snapped);
  }
  if (ended.kind !== "view") {
    turning = false;
    updateButtons();
  }
}

scene.addEventListener("pointerup", endDrag);
scene.addEventListener("pointercancel", endDrag);

drawView();
resetLayers();
paint(cube);
