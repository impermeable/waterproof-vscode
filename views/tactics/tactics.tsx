import { VSCodeButton, VSCodeDivider } from "@vscode/webview-ui-toolkit/react";
import Fuse, { FuseResult, IFuseOptions } from "fuse.js";
import React, { useMemo, useState } from "react";
import { MessageType, TacticsData, Tactic } from "../../shared";

import "../styles/tactics.css";

const vscode = acquireVsCodeApi();

// Configuration for the fuzzy search over proof steps.
// We place an emphasis on the tactic label, but allow the search
// to match the description as well.
const FUSE_OPTIONS: IFuseOptions<Tactic> = {
  keys: [
    { name: "label", weight: 2 },
    { name: "description", weight: 1 },
  ],
  // Allow matches anywhere in the text, not just near the start.
  ignoreLocation: true,
  threshold: 0.2,
  includeScore: true,
};

// Rank search results, preferring a better score and, for equally good
// scores, tactics with a higher `boost`.
const rankResults = (results: FuseResult<Tactic>[]) =>
  results.sort(
    (a, b) =>
      (a.score ?? 0) / (a.item.boost ?? 1) -
      (b.score ?? 0) / (b.item.boost ?? 1),
  );

const ProofAssistant = ({ data }: { data: TacticsData }) => {
  // State variable to track tactic visibility
  const [tacticVisibility, setTacticVisibility] = useState<
    Record<string, boolean>
  >({});
  const [value, setValue] = useState("");

  // Fuzzy search index over the proof steps, rebuilt when the data changes.
  const fuse = useMemo(() => new Fuse(data, FUSE_OPTIONS), [data]);

  // The tactics to display: all of them when the filter is empty,
  // otherwise the fuzzy matches ranked by relevance.
  const filteredTactics = useMemo(() => {
    const query = value.trim();
    if (!query) return data;
    return rankResults(fuse.search(query)).map((result) => result.item);
  }, [data, fuse, value]);

  // Function to toggle tactic visibility
  const toggleVisibility = (tacticName: string) => {
    setTacticVisibility((prevState) => ({
      ...prevState,
      [tacticName]: !prevState[tacticName],
    }));
  };

  //handle button press of inserting a tactic
  const handleInsert = (_event: React.MouseEvent, template: string) => {
    // log the name of the tactic
    vscode.postMessage({
      time: Date.now(),
      type: MessageType.insert,
      body: { symbolLatex: template, symbolUnicode: template, type: "tactics" },
    });
  };

  //handle button press of copying a tactic to the clipboard
  const handleCopy = (_event: React.MouseEvent, name: string) => {
    // put the tactic on the clipboard
    navigator.clipboard.writeText(name);
  };

  // Function to generate code for each tactic
  const generateCode = (tactic: Tactic) => {
    const { label, description, example, template } = tactic;
    // FIXME:
    const name = label;
    const isVisible = tacticVisibility[name];
    return (
      <div key={name} className="tactic-container">
        {/* The header contains the tactic name */}
        <div className="tactic-header">
          <b>{name}</b>
          <div className="button-group">
            {/* There is a insert and copy button next to the tactic */}
            <VSCodeButton
              className="tooltip"
              appearance="primary"
              onClick={(event) => handleCopy(event, name)}
            >
              {"\u2398"}
              <span className="tooltiptext">copy</span>
            </VSCodeButton>
            <VSCodeButton
              className="tooltip"
              appearance="primary"
              onClick={(event) => handleInsert(event, template)}
            >
              {"\u270e"}
              <span className="tooltiptext">insert</span>
            </VSCodeButton>
          </div>
        </div>
        <p className="tactic-description">
          {/* The description of the tactic */}
          <VSCodeButton
            appearance="icon"
            onClick={() => toggleVisibility(name)}
          >
            {isVisible ? "\u25bc" : "\u25b6"}
          </VSCodeButton>
          {description}
        </p>
        {/* The example of the tactic, can be shown or hidden using isVisible */}
        {isVisible && (
          <div className="tactic-example">
            <pre>{example}</pre>
          </div>
        )}
        <VSCodeDivider />
      </div>
    );
  };

  const handleKeyDown = (event: React.KeyboardEvent<HTMLTextAreaElement>) => {
    if (event.key === "Enter" && event.shiftKey) {
      // Handle Shift + Enter key press logic here
      // Prevent adding a new line in the textarea
      event.preventDefault();
    }
  };

  // If text get added, filter
  const handleChange = (event: React.ChangeEvent<HTMLTextAreaElement>) => {
    setValue(event.target.value);
  };

  const handleClick = () => {};

  // The text area to filter the tactics
  return (
    <>
      <div className="text-box">
        <div className="filter">Filter: </div>{" "}
        <textarea
          className="text-area"
          cols={50}
          placeholder="Filter proof steps"
          onKeyDown={handleKeyDown}
          onChange={handleChange}
          onClick={handleClick}
        />
      </div>
      <div className="proof-assistant">
        {/* here we filter the data based on the active tacticsData */}
        {filteredTactics.map((tactic) => generateCode(tactic))}
      </div>
    </>
  );
};

export default ProofAssistant;
